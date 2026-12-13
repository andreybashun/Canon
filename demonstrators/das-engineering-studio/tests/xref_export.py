"""T01: exercise the pinned exporter twice in isolated temporary directories."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

def digest(b):
    return hashlib.sha256(b).hexdigest()

root = Path(__file__).resolve().parents[1]
master = Path("master/das-air-01-m7.json")
tool = Path("tools/export_aircraft.py")
released = Path("studio/data/aircraft.json")
original = (root/master).read_bytes()
public = (root/released).read_bytes()
m = json.loads(original)
g = json.loads(public)
assert digest(original) == "d953c32bca1aa40631f078057c0b924c58ca348a8a1dacb958edac446f73c3f0"
assert digest(public) == "c5555af12013e3d746e6a84519c790c9f72221bfe79affac853dbdaf150073c7"
hashes = []
for _ in range(2):
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp/"studio").mkdir()
        for path in (tool, master):
            (tmp/path).parent.mkdir()
            shutil.copyfile(root/path, tmp/path)
        subprocess.run([sys.executable, "-B", str(tmp/tool)], check=True, stdout=subprocess.PIPE)
        data = (tmp/released).read_bytes()
        assert public == data and (tmp/master).read_bytes() == original
        hashes.append(digest(data))
assert [e["id"] for e in g["entities"]] == m["release_ids"]
assert g["frame"] == m["frame"] and g["manifest"]["observations"] == []
assert g["manifest"]["source_refs"] == [e["source"] for e in g["entities"]]
assert not any((root/"studio").rglob(master.name))
assert (root/master).read_bytes() == original
print(json.dumps(dict(status="PASS", python=sys.version, sha256=hashes, releaseCount=len(m["release_ids"]),
    byteDifferences=0, masterBeforeAfter=digest(original), frame=g["frame"], manifest=g["manifest"]),
    ensure_ascii=False, indent=2))
