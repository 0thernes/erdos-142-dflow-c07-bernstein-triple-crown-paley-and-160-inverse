#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify README.md's verbatim #print axioms block matches audit_artifacts/verify_axioms_output.txt
and strictly forbids sorryAx, Lean.ofReduceBool, Lean.trustCompiler, and custom axioms."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
readme = (ROOT / "README.md").read_text(encoding="utf-8").replace("\r\n", "\n")
axioms_path = ROOT / "audit_artifacts" / "verify_axioms_output.txt"
axioms = axioms_path.read_text(encoding="utf-8").replace("\r\n", "\n").strip()

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")

for bad in FORBIDDEN:
    if bad in axioms:
        sys.exit(f"ERROR: Forbidden axiom {bad!r} found in {axioms_path}")

matches = re.findall(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
    axioms,
    re.S,
)
n_decls = len(matches)
for name, ax_str, no_ax in matches:
    if no_ax:
        continue
    used = {a.strip() for a in ax_str.split(",") if a.strip()}
    extra = used - ALLOWED
    if extra:
        sys.exit(f"ERROR: Disallowed axioms {sorted(extra)} on {name}")

if n_decls != 79:
    sys.exit(f"ERROR: Expected 79 audited declarations, got {n_decls}")

start = "<!-- VERIFY_AXIOMS_START -->\n```text\n"
end = "\n```\n<!-- VERIFY_AXIOMS_END -->"
i = readme.find(start)
j = readme.find(end)
if i < 0 or j < 0 or j <= i:
    sys.exit("ERROR: Missing VERIFY_AXIOMS markers in README.md")

block = readme[i + len(start):j].strip()
if block != axioms:
    sys.exit("ERROR: README.md #print axioms block drifted from audit_artifacts/verify_axioms_output.txt!")

print(f"README axiom drift & purity check PASSED (exact byte match on all {n_decls}/79 declarations; strictly standard axioms).")
