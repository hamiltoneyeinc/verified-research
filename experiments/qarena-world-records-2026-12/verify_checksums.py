#!/usr/bin/env python3
"""Verify SHA-256 integrity of all embedded QArena winning artifacts against records.json."""
import hashlib, json, os, sys

root = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(os.path.join(root, "records.json")))
checked = 0
for rec in data["records"]:
    rel = rec.get("repo_artifact")
    if not rel:
        continue
    p = os.path.join(root, rel)
    if not os.path.exists(p):
        print(f"MISSING: {rel}")
        sys.exit(1)
    h = hashlib.sha256(open(p, "rb").read()).hexdigest()
    if h != rec["sha256"]:
        print(f"HASH MISMATCH: {rel} got {h} expected {rec['sha256']}")
        sys.exit(1)
    checked += 1
print(f"OK: {checked} embedded artifacts match their live QArena server SHA-256 receipts (of {len(data['records'])} total records).")
