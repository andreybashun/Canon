# N-GATE-CI v2.3 отчёт — 2026-12-06T23:02:50

Режим: **core**

## Свидетельство живого прогона

```json
{
  "build_exit": 0,
  "build_log_sha256": "40a55868fb35a63e4a6d780c7ec6a07b3e24dd2b1cc72452e4a3c5525455a62a",
  "head": "e04fefff4e2e8385be946c1651b375eda3c98fd0",
  "inventory_count": 1601,
  "inventory_exit": 0,
  "inventory_kinds": {
    "constructor": 90,
    "def": 801,
    "inductive": 39,
    "recursor": 39,
    "theorem": 632
  },
  "inventory_modules": [
    "Canon",
    "Canon.Arch",
    "Canon.Core",
    "Canon.Tests"
  ],
  "inventory_sha256": "1258f37d71e0c1091fb65278d0de4573151590fece05f8bb0ee74f057be8ec69",
  "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
  "lean_version": "Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
  "mode": "core",
  "profile_exit": 0,
  "profile_sha256": "2325e7e5e272c91fddcc82f29421be92592208b17412f5bc6913c2a3197e2c1b",
  "protocol": "G1-8/02-live-v2",
  "requested_profiles": 310,
  "sha256_after": {
    "Canon.lean": "6ef84726bf364540d0495f225f89ebff9f24e462b4c95e8a5bc29b484dd7a4e8",
    "Canon/Arch.lean": "323083b78ae7c1f39054485a28aad3f7590bbaafebd3deb7287ec044a8279a8a",
    "Canon/Core.lean": "a0d7eda79f4ba106dc3371c032469d799205ef2a8c3b8f80be29718313e45e9d",
    "Canon/Tests.lean": "cbfd3157e6da18c8c2281e9f1df323b5542c66f19325c290b2ad310e0cf72b77",
    "gate_axioms.py": "57980cd91bb97bc2d3b1c82b8268c10798ebf84dcd6a00157626b8133f89afbe",
    "gate_config.json": "2ce583bc940b4251b000b1faa279e122a90cc1a697db15470bd42356da88a48c",
    "lake-manifest.json": "e9d9247efa923d5ad208d041476900d605b4a21d023ae0bdc3d85d609a47c94d",
    "lakefile.toml": "a88252b0ac4548da2bc6838c1f6149f76e87cec211217ff9ccc36eb509aa5694",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
  },
  "sha256_before": {
    "Canon.lean": "6ef84726bf364540d0495f225f89ebff9f24e462b4c95e8a5bc29b484dd7a4e8",
    "Canon/Arch.lean": "323083b78ae7c1f39054485a28aad3f7590bbaafebd3deb7287ec044a8279a8a",
    "Canon/Core.lean": "a0d7eda79f4ba106dc3371c032469d799205ef2a8c3b8f80be29718313e45e9d",
    "Canon/Tests.lean": "cbfd3157e6da18c8c2281e9f1df323b5542c66f19325c290b2ad310e0cf72b77",
    "gate_axioms.py": "57980cd91bb97bc2d3b1c82b8268c10798ebf84dcd6a00157626b8133f89afbe",
    "gate_config.json": "2ce583bc940b4251b000b1faa279e122a90cc1a697db15470bd42356da88a48c",
    "lake-manifest.json": "e9d9247efa923d5ad208d041476900d605b4a21d023ae0bdc3d85d609a47c94d",
    "lakefile.toml": "a88252b0ac4548da2bc6838c1f6149f76e87cec211217ff9ccc36eb509aa5694",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
  }
}
```

## Аксиомный профиль

- **T_COLLAPSE** (Canon.T_COLLAPSE): Classical.choice, Quot.sound, propext
- **T_CERT_IFF** (Canon.T_CERT_IFF): Classical.choice, Quot.sound, propext
- **T_INHERIT** (Canon.T_INHERIT): Classical.choice, Quot.sound, propext
- **T_LOCAL** (Canon.T_LOCAL): Classical.choice, Quot.sound, propext
- **T_CONN** (Canon.T_CONN): Classical.choice, Quot.sound, propext
- **T_VERDICT** (Canon.T_VERDICT): Classical.choice, Quot.sound, propext
- **T_ENVELOPE** (Canon.T_ENVELOPE): Classical.choice, Quot.sound, propext
- **T_LIMITING** (Canon.T_LIMITING): Classical.choice, Quot.sound, propext
- **T_EXTEND** (Canon.T_EXTEND): Classical.choice, Quot.sound, propext
- **T_LIFE_SAFE** (Canon.T_LIFE_SAFE): Classical.choice, Quot.sound, propext
- **T_DISCHARGE** (Canon.T_DISCHARGE): Quot.sound, propext
- **T_DEBT_ZERO** (Canon.T_DEBT_ZERO): Classical.choice, Quot.sound, propext
- **T_REFUTE_ANYWHERE** (Canon.T_REFUTE_ANYWHERE): Classical.choice, Quot.sound, propext
- **T_V_GAP** (Canon.T_V_GAP): Classical.choice, Quot.sound, propext
- **T_V_ROOT** (Canon.T_V_ROOT): Classical.choice, Quot.sound, propext
- **T_V_LEDGER** (Canon.T_V_LEDGER): Classical.choice, Quot.sound, propext
- **T_V_OPEN** (Canon.T_V_OPEN): Classical.choice, Quot.sound, propext
- **T_V_DEBT** (Canon.T_V_DEBT): Classical.choice, Quot.sound, propext
- **T_V_ASSUME** (Canon.T_V_ASSUME): Classical.choice, Quot.sound, propext
- **T_V_NOREF** (Canon.T_V_NOREF): Classical.choice, Quot.sound, propext
- **T_V_LEAF** (Canon.T_V_LEAF): Classical.choice, Quot.sound, propext
- **T_V_UNCOVERED** (Canon.T_V_UNCOVERED): Classical.choice, Quot.sound, propext
- **T_V_UNGROUNDED** (Canon.T_V_UNGROUNDED): Classical.choice, Quot.sound, propext
- **T_V_CYCLE** (Canon.T_V_CYCLE): Classical.choice, Quot.sound, propext
- **T_V_NOROLE** (Canon.T_V_NOROLE): Classical.choice, Quot.sound, propext
- **T_REFUTE_NO_FALSE_ALARM** (Canon.T_REFUTE_NO_FALSE_ALARM): Classical.choice, Quot.sound, propext
- **T_V_COMPUTE** (Canon.T_V_COMPUTE): Classical.choice, Quot.sound, propext
- **T_ENV_MONO** (Canon.T_ENV_MONO): Classical.choice, Quot.sound, propext
- **T_ENV_NOMODELS** (Canon.T_ENV_NOMODELS): Classical.choice, Quot.sound, propext
- **T_CONFIRM** (Canon.T_CONFIRM): Classical.choice, Quot.sound, propext
- **T_REFUTE** (Canon.T_REFUTE): Classical.choice, Quot.sound, propext
- **T_COVERAGE_LOCAL** (Canon.T_COVERAGE_LOCAL): Classical.choice, Quot.sound, propext
- **T_HISTORY_INERT** (Canon.T_HISTORY_INERT): Classical.choice, Quot.sound, propext
- **T_LIFE_V** (Canon.T_LIFE_V): Classical.choice, Quot.sound, propext
- **T_LIFE_NOMODELS** (Canon.T_LIFE_NOMODELS): Classical.choice, Quot.sound, propext
- **T_NO_SELF_EXTEND** (Canon.T_NO_SELF_EXTEND): Classical.choice, Quot.sound, propext
- **T_MEAS_WORST** (Canon.T_MEAS_WORST): Classical.choice, Quot.sound, propext
- **T_LOOP_BOUND** (Canon.T_LOOP_BOUND): Classical.choice, Quot.sound, propext
- **T_LOOP_GROWING** (Canon.T_LOOP_GROWING): Classical.choice, Quot.sound, propext
- **T_OUTCOME_ADMIT** (Canon.T_OUTCOME_ADMIT): Classical.choice, Quot.sound, propext
- **T_DEFAULT_REPAIR** (Canon.T_DEFAULT_REPAIR): Classical.choice, Quot.sound, propext
- **T_ADMIT_SAFE** (Canon.T_ADMIT_SAFE): Classical.choice, Quot.sound, propext
- **T_NO_WITNESS** (Canon.T_NO_WITNESS): Classical.choice, Quot.sound, propext
- **T_PERMIT_ADMIT** (Canon.T_PERMIT_ADMIT): Classical.choice, Quot.sound, propext
- **T_TAIL_DEBT** (Canon.T_TAIL_DEBT): Quot.sound, propext
- **T_TAIL_COVER** (Canon.T_TAIL_COVER): Classical.choice, Quot.sound, propext
- **T_REFUTED_TAIL** (Canon.T_REFUTED_TAIL): Classical.choice, Quot.sound, propext
- **T_REPEAT_FLAG** (Canon.T_REPEAT_FLAG): Classical.choice, Quot.sound, propext
- **T_FLAG_IFF_REPEAT** (Canon.T_FLAG_IFF_REPEAT): Classical.choice, Quot.sound, propext
- **T_DISPOSE_ALLOW** (Canon.T_DISPOSE_ALLOW): Classical.choice, Quot.sound, propext
- **T_FULL_SAFE** (Canon.T_FULL_SAFE): Classical.choice, Quot.sound, propext
- **T_FULL_PROCEDURE** (Canon.T_FULL_PROCEDURE): Classical.choice, Quot.sound, propext
- **T_FULL_SIZING** (Canon.T_FULL_SIZING): Classical.choice, Quot.sound, propext
- **T_FULL_LEDGER** (Canon.T_FULL_LEDGER): Classical.choice, Quot.sound, propext
- **T_FULL_REPORT** (Canon.T_FULL_REPORT): Classical.choice, Quot.sound, propext
- **T_FULL_CLASS** (Canon.T_FULL_CLASS): Classical.choice, Quot.sound, propext
- **T_FULL_FEATURE_UNKNOWN** (Canon.T_FULL_FEATURE_UNKNOWN): Classical.choice, Quot.sound, propext
- **T_FULL_FEATURE_OUT** (Canon.T_FULL_FEATURE_OUT): Classical.choice, Quot.sound, propext
- **T_FULL_RESID_MISMATCH** (Canon.T_FULL_RESID_MISMATCH): Classical.choice, Quot.sound, propext
- **T_FULL_CRITICAL** (Canon.T_FULL_CRITICAL): Classical.choice, Quot.sound, propext
- **T_FULL_SEP** (Canon.T_FULL_SEP): Classical.choice, Quot.sound, propext
- **T_FULL_REFUTED** (Canon.T_FULL_REFUTED): Classical.choice, Quot.sound, propext
- **T_FULL_REFUTED_FLEET** (Canon.T_FULL_REFUTED_FLEET): Classical.choice, Quot.sound, propext
- **T_HIST_UNKNOWN** (Canon.T_HIST_UNKNOWN): Classical.choice, Quot.sound, propext
- **T_NO_SELF_RENEW** (Canon.T_NO_SELF_RENEW): Classical.choice, Quot.sound, propext
- **T_DERIVED_NO_RENEW** (Canon.T_DERIVED_NO_RENEW): Classical.choice, Quot.sound, propext
- **T_RECHECK_ALLOW** (Canon.T_RECHECK_ALLOW): Classical.choice, Quot.sound, propext
- **T_RECHECK_KEEP** (Canon.T_RECHECK_KEEP): Classical.choice, Quot.sound, propext
- **T_CONTROL_REFUTE** (Canon.T_CONTROL_REFUTE): Classical.choice, Quot.sound, propext
- **T_CONTROL_UNSAFE** (Canon.T_CONTROL_UNSAFE): Classical.choice, Quot.sound, propext
- **T_CONTROL_NO_FALSE_ALARM** (Canon.T_CONTROL_NO_FALSE_ALARM): Classical.choice, Quot.sound, propext
- **TEST_collapse_chain** (Canon.TEST_collapse_chain): Classical.choice, Quot.sound, propext
- **TEST_stackOK_chain** (Canon.TEST_stackOK_chain): Classical.choice, Quot.sound, propext
- **TEST_taintC_chain** (Canon.TEST_taintC_chain): Classical.choice, Quot.sound, propext
- **TEST_local_chain** (Canon.TEST_local_chain): Classical.choice, Quot.sound, propext
- **TEST_debt_chain** (Canon.TEST_debt_chain): Classical.choice, Quot.sound, propext
- **TEST_envelope_chain** (Canon.TEST_envelope_chain): Classical.choice, Quot.sound, propext
- **TEST_limiting_chain** (Canon.TEST_limiting_chain): Classical.choice, Quot.sound, propext
- **TEST_extend_chain** (Canon.TEST_extend_chain): Classical.choice, Quot.sound, propext
- **TEST_guard_chain** (Canon.TEST_guard_chain): Classical.choice, Quot.sound, propext
- **TEST_life_wf** (Canon.TEST_life_wf): аксиом не использует
- **TEST_life_debt** (Canon.TEST_life_debt): аксиом не использует
- **TEST_life_safe** (Canon.TEST_life_safe): Classical.choice, Quot.sound, propext
- **TEST_life_no_owner** (Canon.TEST_life_no_owner): аксиом не использует
- **TEST_stackOK_six** (Canon.TEST_stackOK_six): Classical.choice, Quot.sound, propext
- **TEST_verdict_good** (Canon.TEST_verdict_good): Classical.choice, Quot.sound, propext
- **TEST_env_good** (Canon.TEST_env_good): Classical.choice, Quot.sound, propext
- **TEST_life_ok** (Canon.TEST_life_ok): Classical.choice, Quot.sound, propext
- **TEST_life_too_high** (Canon.TEST_life_too_high): Classical.choice, Quot.sound, propext
- **TEST_life_zero** (Canon.TEST_life_zero): Classical.choice, Quot.sound, propext
- **TEST_no_stand_verdict** (Canon.TEST_no_stand_verdict): Classical.choice, Quot.sound, propext
- **TEST_stand_incomplete** (Canon.TEST_stand_incomplete): Classical.choice, Quot.sound, propext
- **TEST_crack_caps** (Canon.TEST_crack_caps): Classical.choice, Quot.sound, propext
- **TEST_atk_uncovered** (Canon.TEST_atk_uncovered): Classical.choice, Quot.sound, propext
- **TEST_atk_fake_evidence** (Canon.TEST_atk_fake_evidence): Classical.choice, Quot.sound, propext
- **TEST_atk_ungrounded** (Canon.TEST_atk_ungrounded): Classical.choice, Quot.sound, propext
- **TEST_atk_root** (Canon.TEST_atk_root): Classical.choice, Quot.sound, propext
- **TEST_atk_leaf** (Canon.TEST_atk_leaf): Classical.choice, Quot.sound, propext
- **TEST_atk_assume** (Canon.TEST_atk_assume): Classical.choice, Quot.sound, propext
- **TEST_assume_registered** (Canon.TEST_assume_registered): Classical.choice, Quot.sound, propext
- **TEST_atk_noref** (Canon.TEST_atk_noref): Classical.choice, Quot.sound, propext
- **TEST_atk_open** (Canon.TEST_atk_open): Classical.choice, Quot.sound, propext
- **TEST_atk_debt** (Canon.TEST_atk_debt): Classical.choice, Quot.sound, propext
- **TEST_atk_ledger** (Canon.TEST_atk_ledger): Classical.choice, Quot.sound, propext
- **TEST_atk_cycle** (Canon.TEST_atk_cycle): Classical.choice, Quot.sound, propext
- **TEST_atk_drop_crack** (Canon.TEST_atk_drop_crack): Classical.choice, Quot.sound, propext
- **TEST_atk_order** (Canon.TEST_atk_order): Classical.choice, Quot.sound, propext
- **TEST_loop_ok** (Canon.TEST_loop_ok): Classical.choice, Quot.sound, propext
- **TEST_loop_grow_bad** (Canon.TEST_loop_grow_bad): Classical.choice, Quot.sound, propext
- **TEST_case_admit** (Canon.TEST_case_admit): Classical.choice, Quot.sound, propext
- **TEST_permit_admit** (Canon.TEST_permit_admit): Classical.choice, Quot.sound, propext
- **TEST_admit_safe_traj** (Canon.TEST_admit_safe_traj): Classical.choice, Quot.sound, propext
- **TEST_case_grow_repair** (Canon.TEST_case_grow_repair): Classical.choice, Quot.sound, propext
- **TEST_case_deep_repair** (Canon.TEST_case_deep_repair): Classical.choice, Quot.sound, propext
- **TEST_bound_six** (Canon.TEST_bound_six): Classical.choice, Quot.sound, propext
- **TEST_report_ok** (Canon.TEST_report_ok): Classical.choice, Quot.sound, propext
- **TEST_full_admit** (Canon.TEST_full_admit): Classical.choice, Quot.sound, propext
- **TEST_full_wrong_class** (Canon.TEST_full_wrong_class): Classical.choice, Quot.sound, propext
- **TEST_full_report_mismatch** (Canon.TEST_full_report_mismatch): Classical.choice, Quot.sound, propext
- **TEST_recheck_keep** (Canon.TEST_recheck_keep): Classical.choice, Quot.sound, propext
- **TEST_control_refute** (Canon.TEST_control_refute): Classical.choice, Quot.sound, propext
- **TEST_no_false_alarm** (Canon.TEST_no_false_alarm): Classical.choice, Quot.sound, propext
- **TEST_full_no_approval** (Canon.TEST_full_no_approval): Classical.choice, Quot.sound, propext
- **TEST_full_sizing_unvalidated** (Canon.TEST_full_sizing_unvalidated): Classical.choice, Quot.sound, propext
- **TEST_atk_nosource** (Canon.TEST_atk_nosource): Classical.choice, Quot.sound, propext
- **TEST_atk_norole** (Canon.TEST_atk_norole): Classical.choice, Quot.sound, propext
- **TEST_role_ok** (Canon.TEST_role_ok): Classical.choice, Quot.sound, propext
- **TEST_tail_debt** (Canon.TEST_tail_debt): Classical.choice, Quot.sound, propext
- **TEST_tail_cover** (Canon.TEST_tail_cover): Classical.choice, Quot.sound, propext
- **TEST_no_history** (Canon.TEST_no_history): Classical.choice, Quot.sound, propext
- **TEST_repeat_flag** (Canon.TEST_repeat_flag): Classical.choice, Quot.sound, propext
- **TEST_atk_history_cover** (Canon.TEST_atk_history_cover): Classical.choice, Quot.sound, propext
- **TEST_no_self_renew** (Canon.TEST_no_self_renew): Classical.choice, Quot.sound, propext
- **TEST_renew_ok** (Canon.TEST_renew_ok): Classical.choice, Quot.sound, propext
- **TEST_full_renewed** (Canon.TEST_full_renewed): Classical.choice, Quot.sound, propext
- **TEST_extend_leaders** (Canon.TEST_extend_leaders): Classical.choice, Quot.sound, propext
- **TEST_life_insp_ok** (Canon.TEST_life_insp_ok): Classical.choice, Quot.sound, propext
- **TEST_atk_self_extend** (Canon.TEST_atk_self_extend): Classical.choice, Quot.sound, propext
- **TEST_atk_dup_source** (Canon.TEST_atk_dup_source): Classical.choice, Quot.sound, propext
- **TEST_atk_forged_ground** (Canon.TEST_atk_forged_ground): Classical.choice, Quot.sound, propext
- **TEST_derived_no_renew** (Canon.TEST_derived_no_renew): Classical.choice, Quot.sound, propext
- **TEST_ledger_unregistered** (Canon.TEST_ledger_unregistered): Classical.choice, Quot.sound, propext
- **TEST_ledger_registered** (Canon.TEST_ledger_registered): Classical.choice, Quot.sound, propext
- **TEST_refuted** (Canon.TEST_refuted): Classical.choice, Quot.sound, propext
- **TEST_refuted_no_admit** (Canon.TEST_refuted_no_admit): Classical.choice, Quot.sound, propext
- **TEST_fleet_before** (Canon.TEST_fleet_before): Classical.choice, Quot.sound, propext
- **TEST_refuted_fleet** (Canon.TEST_refuted_fleet): Classical.choice, Quot.sound, propext
- **TEST_honest_measure** (Canon.TEST_honest_measure): Classical.choice, Quot.sound, propext
- **TEST_atk_refute_other_cell** (Canon.TEST_atk_refute_other_cell): Classical.choice, Quot.sound, propext
- **TEST_atk_refute_other_tail** (Canon.TEST_atk_refute_other_tail): Classical.choice, Quot.sound, propext
- **TEST_atk_refute_nosource** (Canon.TEST_atk_refute_nosource): Classical.choice, Quot.sound, propext
- **TEST_feature_ok** (Canon.TEST_feature_ok): Classical.choice, Quot.sound, propext
- **TEST_feature_unknown** (Canon.TEST_feature_unknown): Classical.choice, Quot.sound, propext
- **TEST_feature_hole** (Canon.TEST_feature_hole): Classical.choice, Quot.sound, propext
- **TEST_feature_srm_outside** (Canon.TEST_feature_srm_outside): Classical.choice, Quot.sound, propext
- **TEST_atk_renew_by_other_tail** (Canon.TEST_atk_renew_by_other_tail): Classical.choice, Quot.sound, propext
- **TEST_atk_refute_after_flight** (Canon.TEST_atk_refute_after_flight): Classical.choice, Quot.sound, propext
- **TEST_atk_report_no_method** (Canon.TEST_atk_report_no_method): Classical.choice, Quot.sound, propext
- **TEST_allow_ok** (Canon.TEST_allow_ok): Classical.choice, Quot.sound, propext
- **TEST_atk_wrong_allow** (Canon.TEST_atk_wrong_allow): Classical.choice, Quot.sound, propext
- **TEST_critical** (Canon.TEST_critical): Classical.choice, Quot.sound, propext
- **TEST_critical_unknown** (Canon.TEST_critical_unknown): Classical.choice, Quot.sound, propext
- **TEST_atk_pits_interact** (Canon.TEST_atk_pits_interact): Classical.choice, Quot.sound, propext
- **TEST_pits_separate** (Canon.TEST_pits_separate): Classical.choice, Quot.sound, propext
- **TEST_atk_removed_ignored** (Canon.TEST_atk_removed_ignored): Classical.choice, Quot.sound, propext
- **T_FULL_REFUTED_LOOP** (Canon.T_FULL_REFUTED_LOOP): Classical.choice, Quot.sound, propext
- **T_FULL_REFUTED_LOOP_FLEET** (Canon.T_FULL_REFUTED_LOOP_FLEET): Classical.choice, Quot.sound, propext
- **T_FLIGHT_REFUTE_METHOD** (Canon.T_FLIGHT_REFUTE_METHOD): Classical.choice, Quot.sound, propext
- **T_FLIGHT_REFUTE_LOOP** (Canon.T_FLIGHT_REFUTE_LOOP): Classical.choice, Quot.sound, propext
- **T_FLIGHT_NO_FALSE_ALARM** (Canon.T_FLIGHT_NO_FALSE_ALARM): Classical.choice, Quot.sound, propext
- **TEST_flight_refuted** (Canon.TEST_flight_refuted): Classical.choice, Quot.sound, propext
- **TEST_flight_refuted_loop** (Canon.TEST_flight_refuted_loop): Classical.choice, Quot.sound, propext
- **TEST_flight_refuted_fleet** (Canon.TEST_flight_refuted_fleet): Classical.choice, Quot.sound, propext
- **TEST_flight_refuted_loop_fleet** (Canon.TEST_flight_refuted_loop_fleet): Classical.choice, Quot.sound, propext
- **TEST_flight_honest** (Canon.TEST_flight_honest): Classical.choice, Quot.sound, propext
- **TEST_flight_within** (Canon.TEST_flight_within): Classical.choice, Quot.sound, propext
- **TEST_atk_flight_expired** (Canon.TEST_atk_flight_expired): Classical.choice, Quot.sound, propext
- **TEST_atk_flight_nosource** (Canon.TEST_atk_flight_nosource): Classical.choice, Quot.sound, propext
- **TEST_atk_flight_other_tail** (Canon.TEST_atk_flight_other_tail): Classical.choice, Quot.sound, propext
- **T_SLICE_UNKNOWN** (Canon.T_SLICE_UNKNOWN): Quot.sound, propext
- **T_SLICE_NARROW** (Canon.T_SLICE_NARROW): Quot.sound, propext
- **T_FULL_MATERIAL_UNKNOWN** (Canon.T_FULL_MATERIAL_UNKNOWN): Classical.choice, Quot.sound, propext
- **T_FULL_TYPE** (Canon.T_FULL_TYPE): Classical.choice, Quot.sound, propext
- **TEST_flight_narrow** (Canon.TEST_flight_narrow): Classical.choice, Quot.sound, propext
- **TEST_slice_narrow** (Canon.TEST_slice_narrow): Classical.choice, Quot.sound, propext
- **TEST_slice_unknown_blocks** (Canon.TEST_slice_unknown_blocks): Classical.choice, Quot.sound, propext
- **TEST_full_material_unknown** (Canon.TEST_full_material_unknown): Classical.choice, Quot.sound, propext
- **TEST_full_type_other** (Canon.TEST_full_type_other): Classical.choice, Quot.sound, propext
- **TEST_full_type_missing** (Canon.TEST_full_type_missing): Classical.choice, Quot.sound, propext
- **T_FULL_ENVIRONMENT** (Canon.T_FULL_ENVIRONMENT): Classical.choice, Quot.sound, propext
- **TEST_env_class_debt** (Canon.TEST_env_class_debt): Classical.choice, Quot.sound, propext
- **T_FULL_INTERVAL** (Canon.T_FULL_INTERVAL): Classical.choice, Quot.sound, propext
- **T_FULL_ELEM_UNKNOWN** (Canon.T_FULL_ELEM_UNKNOWN): Classical.choice, Quot.sound, propext
- **T_FULL_ELEM_OUT** (Canon.T_FULL_ELEM_OUT): Classical.choice, Quot.sound, propext
- **T_FULL_BOUNDARY** (Canon.T_FULL_BOUNDARY): Classical.choice, Quot.sound, propext
- **TEST_full_boundary** (Canon.TEST_full_boundary): Classical.choice, Quot.sound, propext
- **TEST_interval_debt** (Canon.TEST_interval_debt): Classical.choice, Quot.sound, propext
- **TEST_elem_unknown** (Canon.TEST_elem_unknown): Classical.choice, Quot.sound, propext
- **TEST_elem_out** (Canon.TEST_elem_out): Classical.choice, Quot.sound, propext
- **TEST_atk_interval_long** (Canon.TEST_atk_interval_long): Classical.choice, Quot.sound, propext
- **TEST_atk_days_beyond_model** (Canon.TEST_atk_days_beyond_model): Classical.choice, Quot.sound, propext
- **T_FULL_MATERIAL_OUT** (Canon.T_FULL_MATERIAL_OUT): Classical.choice, Quot.sound, propext
- **T_FULL_LOOP_NODE** (Canon.T_FULL_LOOP_NODE): Classical.choice, Quot.sound, propext
- **T_FULL_LOOP_AUTHORED** (Canon.T_FULL_LOOP_AUTHORED): Classical.choice, Quot.sound, propext
- **genRule_ok** (Canon.genRule_ok): Classical.choice, Quot.sound, propext
- **testRule_ok** (Canon.testRule_ok): Classical.choice, Quot.sound, propext
- **TEST_loop_node** (Canon.TEST_loop_node): Classical.choice, Quot.sound, propext
- **TEST_atk_loop_authored** (Canon.TEST_atk_loop_authored): Classical.choice, Quot.sound, propext
- **TEST_atk_material_outside** (Canon.TEST_atk_material_outside): Classical.choice, Quot.sound, propext
- **TEST_atk_tail_usage** (Canon.TEST_atk_tail_usage): Classical.choice, Quot.sound, propext
- **TEST_atk_bound** (Canon.TEST_atk_bound): Classical.choice, Quot.sound, propext
- **TEST_atk_allow** (Canon.TEST_atk_allow): Classical.choice, Quot.sound, propext
- **TEST_atk_shrink** (Canon.TEST_atk_shrink): Classical.choice, Quot.sound, propext
- **T_FULL_ENV_CLASS** (Canon.T_FULL_ENV_CLASS): Classical.choice, Quot.sound, propext
- **T_FULL_CLASS_AUTHORED** (Canon.T_FULL_CLASS_AUTHORED): Classical.choice, Quot.sound, propext
- **TEST_env_node** (Canon.TEST_env_node): Classical.choice, Quot.sound, propext
- **TEST_atk_case_class** (Canon.TEST_atk_case_class): Classical.choice, Quot.sound, propext
- **TEST_env_spill** (Canon.TEST_env_spill): Classical.choice, Quot.sound, propext
- **T_FULL_SIZING_UNCLEANED** (Canon.T_FULL_SIZING_UNCLEANED): Classical.choice, Quot.sound, propext
- **T_FULL_SRM_UNRECONCILED** (Canon.T_FULL_SRM_UNRECONCILED): Classical.choice, Quot.sound, propext
- **T_FULL_LOOP_UNGROUNDED** (Canon.T_FULL_LOOP_UNGROUNDED): Classical.choice, Quot.sound, propext
- **TEST_atk_self_cover** (Canon.TEST_atk_self_cover): Classical.choice, Quot.sound, propext
- **TEST_atk_srm_unreconciled** (Canon.TEST_atk_srm_unreconciled): Classical.choice, Quot.sound, propext
- **TEST_atk_recon_nosource** (Canon.TEST_atk_recon_nosource): Classical.choice, Quot.sound, propext
- **T_FULL_SUPERSEDED** (Canon.T_FULL_SUPERSEDED): Classical.choice, Quot.sound, propext
- **TEST_atk_superseded** (Canon.TEST_atk_superseded): Classical.choice, Quot.sound, propext
- **TEST_atk_superseded_outside** (Canon.TEST_atk_superseded_outside): Classical.choice, Quot.sound, propext
- **T_FULL_SRM_FINDING** (Canon.T_FULL_SRM_FINDING): Classical.choice, Quot.sound, propext
- **T_FULL_NEG_TOL** (Canon.T_FULL_NEG_TOL): Classical.choice, Quot.sound, propext
- **TEST_atk_srm_finding** (Canon.TEST_atk_srm_finding): Classical.choice, Quot.sound, propext
- **TEST_atk_neg_tol** (Canon.TEST_atk_neg_tol): Classical.choice, Quot.sound, propext
- **T_FULL_SRM_NODE** (Canon.T_FULL_SRM_NODE): Classical.choice, Quot.sound, propext
- **TEST_atk_srm_old_node** (Canon.TEST_atk_srm_old_node): Classical.choice, Quot.sound, propext
- **TEST_atk_rule_other_node** (Canon.TEST_atk_rule_other_node): Classical.choice, Quot.sound, propext
- **TEST_srm_node** (Canon.TEST_srm_node): Classical.choice, Quot.sound, propext
- **T_FULL_REPORT_SUPERSEDED** (Canon.T_FULL_REPORT_SUPERSEDED): Classical.choice, Quot.sound, propext
- **T_FULL_TREE_NODE** (Canon.T_FULL_TREE_NODE): Classical.choice, Quot.sound, propext
- **T_FULL_SEP_OPEN** (Canon.T_FULL_SEP_OPEN): Classical.choice, Quot.sound, propext
- **TEST_hist_ok** (Canon.TEST_hist_ok): Classical.choice, Quot.sound, propext
- **TEST_repeat_admit** (Canon.TEST_repeat_admit): Classical.choice, Quot.sound, propext
- **TEST_atk_report_superseded** (Canon.TEST_atk_report_superseded): Classical.choice, Quot.sound, propext
- **TEST_feature_sizing_gap** (Canon.TEST_feature_sizing_gap): Classical.choice, Quot.sound, propext
- **TEST_atk_sep_other_node** (Canon.TEST_atk_sep_other_node): Classical.choice, Quot.sound, propext
- **TEST_atk_spill_ignored** (Canon.TEST_atk_spill_ignored): Classical.choice, Quot.sound, propext
- **TEST_env_tail** (Canon.TEST_env_tail): Classical.choice, Quot.sound, propext
- **TEST_atk_tree_other_node** (Canon.TEST_atk_tree_other_node): Classical.choice, Quot.sound, propext
- **TEST_atk_tree_undeclared** (Canon.TEST_atk_tree_undeclared): Classical.choice, Quot.sound, propext
- **T_ARCH_WASHER** (Canon.T_ARCH_WASHER): propext
- **T_ARCH_SEAM** (Canon.T_ARCH_SEAM): propext
- **T_ARCH_INHERIT** (Canon.T_ARCH_INHERIT): propext
- **T_ARCH_REASON** (Canon.T_ARCH_REASON): Classical.choice, Quot.sound, propext
- **T_PIT_OWNERS** (Canon.T_PIT_OWNERS): аксиом не использует
- **T_PIT_SPLIT** (Canon.T_PIT_SPLIT): Classical.choice, Quot.sound, propext
- **T_PIT_ARCH** (Canon.T_PIT_ARCH): Classical.choice, Quot.sound, propext
- **T_PIT_REASON** (Canon.T_PIT_REASON): Classical.choice, Quot.sound, propext
- **T_PIT_CORE_SAFE** (Canon.T_PIT_CORE_SAFE): Classical.choice, Quot.sound, propext
- **TEST_pit_arch_seams** (Canon.TEST_pit_arch_seams): аксиом не использует
- **Reach.trans** (Canon.Reach.trans): Classical.choice, Quot.sound, propext
- **mem_taint** (Canon.mem_taint): Classical.choice, Quot.sound, propext
- **reach_undconn** (Canon.reach_undconn): Classical.choice, Quot.sound, propext
- **grow_sound** (Canon.grow_sound): Classical.choice, Quot.sound, propext
- **growN_sound** (Canon.growN_sound): Classical.choice, Quot.sound, propext
- **mem_growN** (Canon.mem_growN): Classical.choice, Quot.sound, propext
- **basisC_sound** (Canon.basisC_sound): Classical.choice, Quot.sound, propext
- **mem_basisC_self** (Canon.mem_basisC_self): Classical.choice, Quot.sound, propext
- **closed_complete** (Canon.closed_complete): Classical.choice, Quot.sound, propext
- **taintC_sound** (Canon.taintC_sound): Classical.choice, Quot.sound, propext
- **taintC_complete** (Canon.taintC_complete): Classical.choice, Quot.sound, propext
- **debtTaint_complete** (Canon.debtTaint_complete): Classical.choice, Quot.sound, propext
- **mem_gapsAll** (Canon.mem_gapsAll): Classical.choice, Quot.sound, propext
- **envOf_le** (Canon.envOf_le): Classical.choice, Quot.sound, propext
- **permit_of_allow** (Canon.permit_of_allow): Classical.choice, Quot.sound, propext
- **permit_of_repair** (Canon.permit_of_repair): Classical.choice, Quot.sound, propext
- **sliceM_tail** (Canon.sliceM_tail): Quot.sound, propext
- **sliceL_tail** (Canon.sliceL_tail): Quot.sound, propext
- **residOK_of** (Canon.residOK_of): Classical.choice, Quot.sound, propext
- **dispose_allow** (Canon.dispose_allow): Classical.choice, Quot.sound, propext
- **chainAdj_wf** (Canon.chainAdj_wf): Classical.choice, Quot.sound, propext
- **chainAdj_src** (Canon.chainAdj_src): Classical.choice, Quot.sound, propext
- **sixAdj_wf** (Canon.sixAdj_wf): Classical.choice, Quot.sound, propext
- **sixAdj_src** (Canon.sixAdj_src): Classical.choice, Quot.sound, propext
- **confStep_none** (Canon.confStep_none): Quot.sound, propext
- **confStep_some** (Canon.confStep_some): Quot.sound, propext
- **capStep_none** (Canon.capStep_none): Quot.sound, propext
- **capStep_some** (Canon.capStep_some): Quot.sound, propext
- **confStep_comm** (Canon.confStep_comm): Quot.sound, propext
- **capStep_comm** (Canon.capStep_comm): Quot.sound, propext
- **foldr_perm** (Canon.foldr_perm): Quot.sound, propext
- **capFold_mono** (Canon.capFold_mono): Quot.sound, propext
- **filter_skip** (Canon.filter_skip): Classical.choice, Quot.sound, propext
- **filter_take** (Canon.filter_take): Classical.choice, Quot.sound, propext
- **filter_none** (Canon.filter_none): Classical.choice, Quot.sound, propext
- **reach04** (Canon.reach04): Classical.choice, Quot.sound, propext
- **reach14** (Canon.reach14): Classical.choice, Quot.sound, propext
- **reach24** (Canon.reach24): Classical.choice, Quot.sound, propext
- **reach34** (Canon.reach34): Classical.choice, Quot.sound, propext
- **reach54** (Canon.reach54): Classical.choice, Quot.sound, propext
- **cycAdj_wf** (Canon.cycAdj_wf): Classical.choice, Quot.sound, propext
- **cycAdj_src** (Canon.cycAdj_src): Classical.choice, Quot.sound, propext
- **loopT_ok** (Canon.loopT_ok): Classical.choice, Quot.sound, propext
- **trajA_step** (Canon.trajA_step): Classical.choice, Quot.sound, propext
- **residT_c4u** (Canon.residT_c4u): Quot.sound, propext
- **residT_c4** (Canon.residT_c4): Quot.sound, propext
- **residT_deep** (Canon.residT_deep): Classical.choice, Quot.sound, propext
- **hist_tail** (Canon.hist_tail): Quot.sound, propext
- **hist_tailB** (Canon.hist_tailB): Quot.sound, propext
- **resid_cell** (Canon.resid_cell): Classical.choice, Quot.sound, propext
- **shrink_half** (Canon.shrink_half): Quot.sound, propext
- **loop_full** (Canon.loop_full): Classical.choice, Quot.sound, propext
- **mem_issue_full** (Canon.mem_issue_full): Classical.choice, Quot.sound, propext

## Инвентаризация окружения Lean

- деклараций: 1601
- теорем в окружении: 632
- теорем вне текстового профиля: 322
- виды: constructor=90, def=801, inductive=39, recursor=39, theorem=632
- модулей с декларациями: Canon.Arch, Canon.Core, Canon.Tests

## Скан

- файлов просмотрено: **4**
- теорем найдено: 310
- типизированных sorry: 0; именованных долгов-аксиом: 0

## Taint (долг)

- пусто

## ГЕЙТ ПРОЙДЕН

