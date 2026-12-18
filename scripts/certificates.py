#!/usr/bin/env python3
"""Verify and unpack the entropy certificates, preserving their exact JSON bytes.

Each line in metN-AAAA-BBBB.jsonl.xz is [N, orbit_id, certificate_rows].
The IDs are one-based indices in catalog.json. Only entropy cases have rows.
"""

import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
from tempfile import TemporaryDirectory

from geometry import require

DATA = Path(__file__).resolve().parents[1] / "data"
MANIFEST = "6296c5cac8f35bef98e9dd46936c57a9102dfbdecce6778243037ae420b80b0f"
CATALOG = "1317d7e912b04dd45a31346778787011986ddeb2528cf32dba5d83f878405549"
EXTRACTED = "7f6f8346d7622e3da143fb6041d397af0c20b366eb289f4e5d6fd86b12a9590a"


def verify(root, names):
    """Check the digest of the ordered SHA-256 list for all extracted files."""
    require({p.name for p in root.iterdir()} == set(names), f"unexpected file list in {root}")
    digest = sha256()
    for name in names:
        file = root / name
        require(file.is_file() and not file.is_symlink(), f"invalid certificate file {file}")
        digest.update(f"{sha256(file.read_bytes()).hexdigest()}  {name}\n".encode("ascii"))
    require(digest.hexdigest() == EXTRACTED, f"certificate hash mismatch in {root}")


def unpack(output):
    manifest = (DATA / "SHA256SUMS").read_bytes()
    require(sha256(manifest).hexdigest() == MANIFEST, "incorrect SHA256SUMS")
    files = []
    for record in manifest.decode("ascii").splitlines():
        hash_value, name = record.split("  ")
        path = DATA / name
        require(sha256(path.read_bytes()).hexdigest() == hash_value, f"incorrect hash for {name}")
        files.append(path)
    require(set(DATA.glob("*.jsonl.xz")) == set(files[1:]), "unexpected certificate group")
    catalog = files[0].read_bytes()
    require(sha256(catalog).hexdigest() == CATALOG, "incorrect metric catalog")
    metrics = json.loads(catalog)
    ids = [(n, i) for n in (7, 8) for i, rec in enumerate(metrics[str(n)], 1)
           if rec["route"] == "entropy"]
    require(len(ids) == 2323, "unexpected number of entropy cases")
    names = ["catalog.json"] + [f"p{n}_{i}.json" for n, i in ids]
    if output.is_dir() and any(output.iterdir()):
        verify(output, names)
        return

    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        root = Path(tmp) / "data"
        root.mkdir()
        (root / "catalog.json").write_bytes(catalog)
        index = 0
        for path in files[1:]:
            with lzma.open(path, "rb") as stream:
                for line in stream:
                    require(index < len(ids), f"extra record in {path}")
                    n, i = ids[index]
                    prefix = f"[{n},{i},".encode("ascii")
                    require(line.startswith(prefix) and line.endswith(b"]\n"),
                            f"expected MET{n} orbit {i} in {path}")
                    (root / names[index + 1]).write_bytes(line[len(prefix):-2])
                    index += 1
        require(index == len(ids), "missing certificate records")
        verify(root, names)
        root.replace(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="empty directory or previously verified data")
    unpack(parser.parse_args().output)
    print("PASS catalog and 2,323 certificates", EXTRACTED)
