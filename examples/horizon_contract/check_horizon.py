#!/usr/bin/env python3
"""Exact, dimensionless contract control; no physical model or Lean claim.

Run: python check_horizon.py [case.json]
Piecewise-affine trajectories are checked on their complete common partition,
not on a sampling grid. JSON output contains no elapsed-time or machine fields.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys


def interval(raw, name):
    if not isinstance(raw, list) or len(raw) != 2:
        raise ValueError(name + ": nonempty bounded interval required")
    lo, hi = map(Q, raw)
    if lo > hi:
        raise ValueError(name + ": empty interval")
    return lo, hi


def validate(p):
    if not p or p[0][0] != 0:
        raise ValueError("trajectory must cover its domain from zero")
    for i, (a, b, k, m) in enumerate(p):
        if a >= b:
            raise ValueError("positive segment length required")
        if i:
            _, last_b, last_k, last_m = p[i - 1]
            if a != last_b or k + m * a != last_k + last_m * a:
                raise ValueError("trajectory must be contiguous and continuous")


def trajectory(x, c, f, stop, T, offset=Q(0)):
    if not (0 <= stop <= T) or T <= 0:
        raise ValueError("invalid checked domain")
    p = []
    if stop > 0:
        p.append((Q(0), stop, x + offset, c + f))
    if stop < T:
        p.append((stop, T, x + c * stop + offset, f))
    validate(p)
    return p


def value(p, t):
    for a, b, k, m in p:
        if a <= t <= b:
            return k + m * t
    raise ValueError("time outside checked domain")


def covers(upper, reference):
    validate(upper)
    validate(reference)
    if upper[-1][1] != reference[-1][1]:
        return False
    # A difference of affine functions attains its minimum at a segment end.
    knots = sorted({t for p in (upper, reference) for a, b, _, _ in p for t in (a, b)})
    return all(value(upper, t) >= value(reference, t) for t in knots)


def first_hit(p, threshold):
    validate(p)
    for a, b, k, m in p:
        if k + m * a >= threshold:
            return a
        if m > 0:
            t = (threshold - k) / m
            if a <= t <= b:
                return t
    return None  # No crossing in the checked domain; never means infinite life.


def show(q):
    return None if q is None else str(q)


def run(data):
    K = interval(data["K_obs"], "K_obs")
    G = interval(data["gamma"], "gamma")
    if not (G[0] <= K[0] <= K[1] <= G[1]):
        raise ValueError("unsound encoding: K_obs is not a subset of gamma")
    T, threshold = Q(data["verified_horizon"]), Q(data["failure_at"])
    c, f = Q(data["saturating_rate"]), Q(data["continuing_rate"])
    stop, delta = Q(data["saturation_time"]), Q(data["upper_enclosure_offset"])
    if c < 0 or f < 0 or delta < 0:
        raise ValueError("this fixture requires nonnegative rates and upper offset")

    scenarios = {}
    for name, rate, arrest in [
        ("continued", f, T),
        ("one_contribution_saturates", f, stop),
        ("no_crossing_to_T", Q(data["no_crossing_continuing_rate"]), stop),
    ]:
        # d(t;x) increases with x. The right endpoint therefore gives the exact
        # robust first exit over each entire interval, not just sampled states.
        raw = trajectory(K[1], c, rate, arrest, T)
        lang = trajectory(G[1], c, rate, arrest, T)
        upper = trajectory(G[1], c, rate, arrest, T, delta)
        lower = trajectory(G[1], c, rate, arrest, T, -delta)
        assert covers(lang, raw) and covers(upper, lang) and covers(lang, lower)
        tr, tl, tc, late = [first_hit(p, threshold) for p in (raw, lang, upper, lower)]
        price = None
        if all(t is not None for t in (tr, tl, tc)):
            assert tc <= tl <= tr
            if late is not None:
                assert tl <= late
            loss, representation, computation = tr - tc, tr - tl, tl - tc
            assert loss == representation + computation
            price = dict(total=show(loss), language=show(representation), computation=show(computation))
        clipped = [T if t is None else t for t in (tr, tl, tc)]
        scenarios[name] = {
            "tau_raw": show(tr), "tau_lang": show(tl), "tau_cert": show(tc),
            "late_bound_for_tau_lang_only": show(late),
            "status": ("finite_exits" if price is not None else
                       "verified_through_T" if tc is None else "partially_censored"),
            "verified_T": show(T), "full_horizon_price": price,
            "truncated_price_at_T": show(clipped[0] - clipped[2]),
            "certified_checked_interval": {"from": "0", "to": show(clipped[2]), "to_inclusive": tc is None},
            "infinite_lifetime_claimed": False,
        }

    a = scenarios["one_contribution_saturates"]
    assert (a["tau_raw"], a["tau_lang"], a["tau_cert"]) == ("4", "3", "5/2")
    assert a["full_horizon_price"] == {"total": "3/2", "language": "1", "computation": "1/2"}
    b = scenarios["continued"]
    assert (b["tau_raw"], b["tau_lang"], b["tau_cert"]) == ("3", "5/2", "9/4")

    # Boundary convention: first d >= 1 is excluded from the admitted interval.
    upper = trajectory(G[1], c, f, stop, T, delta)
    lang = trajectory(G[1], c, f, stop, T)
    tc = first_hit(upper, threshold)
    assert tc == Q(5, 2) and value(upper, tc) == threshold
    assert all(m > 0 for _, _, _, m in upper)  # All preceding values are lower.
    boundary = {"start": "0", "end": show(tc), "end_inclusive": False,
                "upper_value_at_end": show(value(upper, tc))}

    no_cross = trajectory(G[1], c, Q(data["no_crossing_continuing_rate"]), stop, T, delta)
    assert first_hit(no_cross, threshold) is None
    assert value(no_cross, T) == Q(7, 8) < threshold

    rejected_initial_sets = {}
    for name, raw_interval in (
        ("empty_encoding", []),
        ("inconsistent_interval", ["1/4", "1/8"]),
        ("unknown_interval", None),
    ):
        try:
            interval(raw_interval, "X0")
        except ValueError:
            rejected_initial_sets[name] = True
        else:
            raise AssertionError(name + " was silently accepted")

    # A narrower interval is not a conservative encoding of the same inputs.
    unsound = dict(data, gamma=["1/8", "1/5"])
    try:
        run(unsound)
    except ValueError as exc:
        assert "K_obs is not a subset of gamma" in str(exc)
    else:
        raise AssertionError("unsound initial-state encoding was accepted")

    wrong_upper = trajectory(G[1], c, f, stop, T, -delta)
    assert not covers(wrong_upper, lang)
    assert first_hit(wrong_upper, threshold) == Q(7, 2) > first_hit(lang, threshold)

    # Endpoint-only checking falsely accepts an envelope that misses a first exit.
    triangle = [(Q(0), Q(1), Q(1, 2), Q(1)), (Q(1), Q(2), Q(5, 2), Q(-1))]
    flat = [(Q(0), Q(2), Q(3, 4), Q(0))]
    assert all(value(flat, t) >= value(triangle, t) for t in (Q(0), Q(2)))
    assert not covers(flat, triangle)
    assert first_hit(triangle, Q(1)) == Q(1, 2) and first_hit(flat, Q(1)) is None

    # Uniform state error alone gives no fixed quantitative time-error bound.
    eps, slope = Q(1, 1000), Q(1, 1000000)
    slow_ref = [(Q(0), Q(3000), 1 - 2 * eps, slope)]
    slow_up = [(Q(0), Q(3000), 1 - eps, slope)]
    assert covers(slow_up, slow_ref)
    slow_r, slow_u = first_hit(slow_ref, Q(1)), first_hit(slow_up, Q(1))
    assert (slow_r, slow_u, slow_r - slow_u) == (Q(2000), Q(1000), Q(1000))

    return {
        "case_id": data["case_id"], "status": "PASS", "arithmetic": "exact_rational",
        "source_versions": {"canon": data["canon_sha"], "sound_slices": data["ss_sha"]},
        "units": {"time": data["time_unit"], "indicator": data["damage_unit"]},
        "scope": "synthetic contract control; not a physical C3 result or operating approval",
        "scenarios": scenarios, "safe_interval_principal_case": boundary,
        "negative_controls": {
            "invalid_initial_sets_rejected": rejected_initial_sets,
            "unsound_encoding": "rejected",
            "wrong_enclosure_direction": "rejected; would overstate tau_lang as 7/2 instead of 3",
            "endpoint_only_enclosure": {"rejected": True, "actual_hit": "1/2", "claimed_hit": None},
            "small_slope": {"state_error": show(eps), "reference_hit": show(slow_r),
                            "upper_hit": show(slow_u), "time_gap": show(slow_r - slow_u)},
            "false_infinity": "rejected; no crossing is recorded only through T=6",
        },
        "principal_relative_price": show(Q(a["full_horizon_price"]["total"]) / Q(a["tau_raw"])),
        "principal_price_percent": show(100 * Q(a["full_horizon_price"]["total"]) / Q(a["tau_raw"])),
        "engineering_outcome": "ENGINEER_CONTEXT",
        "actual_aircraft_case_assessed": False,
        "repair_basis_supplied": False,
        "repeat_status": "unknown",
        "remaining_basis": [
            "observational_coverage", "physical_model_and_applicability",
            "SS_error_to_criterion_transfer", "joint_resource_and_calendar",
            "CPCP_and_spatial_integration", "operational_acceptance_and_recipient",
            "applicable_repair_procedure"
        ],
        "physical_validation": False, "lean_checked": False, "ss_theorem_transfer_claimed": False,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O: the exact verification assertions must be enabled")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("case.json")
    result = run(json.loads(path.read_text(encoding="utf-8")))
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
