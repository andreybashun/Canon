"""Export the synthetic release from its separate CAD-like master. Python stdlib."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "master" / "das-air-01-m7.json"
TARGET = ROOT / "studio" / "data" / "aircraft.json"
FIELDS = ("id", "label", "role", "ata", "anchor", "source", "surface_id",
          "instance_id", "place_id", "peer", "detail")
GEOMETRY = {
    "box": ("c", "s", "rz"), "ellipsoid": ("c", "s"),
    "prism": ("points",), "loft": ("cx", "stations"), "volume": ("min", "max")
}


def export(master):
    release = master.get("release", "REL-01")
    history = [*master.get("prior_releases", []), {"id": release,
               "source_version": master["version"], "geometry_version": master["geometry_version"]}]
    by_id = {entity["id"]: entity for entity in master["entities"]}
    released = []
    for id_ in master["release_ids"]:
        entity = by_id[id_]
        record = {key: entity[key] for key in FIELDS if key in entity}
        record["parts"] = [
            {key: part[key] for key in ("kind", "color", *GEOMETRY[part["kind"]])}
            for part in entity["parts"]
        ]
        for part, public in zip(entity["parts"], record["parts"]):
            if part["kind"] == "loft" and "nose_cap" in part:
                public["nose_cap"] = {k: part["nose_cap"][k] for k in ("tip_z", "radius_x", "radius_y")}
                if part["nose_cap"].get("transition") == "curvature_matched":
                    public["nose_cap"]["transition"] = "curvature_matched"
        released.append(record)
    return {
        "product": master["id"], "master_version": master["version"],
        "geometry_version": master["geometry_version"], "configuration": "CFG-01",
        "frame": master["frame"], "initial": master["initial"], "entities": released,
        "manifest": {
            "release": release, "source_refs": [e["source"] for e in released],
            "transform": "AIR-F1 identity, metres; analytic primitives and synthetic loft stations",
            "scope": "Explicitly released synthetic geometry; other source content is undisclosed.",
            "ata": "Synthetic many-to-many mapping. External volumes have no ATA code.",
            "observations": [], "history": history
        }
    }


if __name__ == "__main__":
    data = export(json.loads(SOURCE.read_text(encoding="utf-8")))
    blob = (json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()
    TARGET.parent.mkdir(exist_ok=True)
    TARGET.write_bytes(blob)
    print(TARGET.name, hashlib.sha256(blob).hexdigest())
