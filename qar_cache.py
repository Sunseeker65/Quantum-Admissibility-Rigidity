#!/usr/bin/env python3
"""Incremental QAR verification; canonical QAR.lean remains the sole source.

Uses the existing verify.py for inventory, source integrity and the complete
axiom audit. The split is enabled only at a reviewed boundary, byte-exact after CRLF-to-LF normalization.
Generated Lean modules and Lake config changes are local to the CI process.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
REPORT = ROOT / 'qar-report'
QAR = ROOT / 'QAR.lean'
CORE = ROOT / 'QARCore.lean'
LAKE = ROOT / 'lakefile.toml'
MARKER = b'/-! A29. Direct meromorphic spectral rigidity.'
# Prefix of A29.1: A28.1 proof content, plus the documented comment cleanup
# and two tactic-wrapper edits. The prefix is rebuilt the first time.
PREFIX_SHA256 = '8560e95d11c1152bdd32c2e20ae14fed5351d7c6578e44f32f620054ff6b4c83'
CORE_TARGETS = 3766  # Five QARTransfer targets are outside QAR.lean.
ACTIVE_HEADER = (b'module\n\npublic import Mathlib\npublic import SAP\n'
                 b'public import QARCore\n\n@[expose] public section\n\nnamespace QAR\n\n')
LIBRARY = b'\n[[lean_lib]]\nname = "QARCore"\n'


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fingerprint(parts: list[tuple[str, bytes]]) -> str:
    h = hashlib.sha256()
    for name, data in parts:
        h.update(name.encode() + b'\0' + len(data).to_bytes(8, 'big') + data)
    return h.hexdigest()


def output(name: str, value: str) -> None:
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as f:
            f.write(f'{name}={value}\n')
    print(f'QAR cache: {name}={value}', flush=True)


def split_source(source: bytes):
    """Return generated core/active bytes or a reason for a safe full build."""
    source = source.replace(b'\r\n', b'\n')
    if source.count(MARKER) != 1:
        return None, 'A29 boundary missing or ambiguous'
    prefix, suffix = source.split(MARKER, 1)
    actual = sha(prefix)
    if actual != PREFIX_SHA256:
        return None, (f'reviewed Core prefix changed; monolithic verification required '
                      f'(normalized SHA-256={actual}, expected={PREFIX_SHA256}, '
                      f'prefix bytes={len(prefix)})')
    if not source.rstrip().endswith(b'end QAR'):
        return None, 'unexpected final namespace boundary'
    # Preserve the original line numbers in active diagnostics.
    padding = prefix.count(b'\n') - ACTIVE_HEADER.count(b'\n')
    if padding < 0:
        return None, 'invalid line offset'
    core = prefix + b'end QAR\n'
    active = ACTIVE_HEADER + b'\n' * padding + MARKER + suffix
    return (core, active), 'reviewed A29 boundary'


def inventory(code: bytes, uncomment) -> list[str]:
    return re.findall(r'^(?:(?:public|protected|noncomputable)\s+)*'
                      r'(?:theorem|lemma)\s+([^\s:{(]+)',
                      uncomment(code.replace(b'\r\n', b'\n').decode('utf-8')), re.M)


def check_inventory(source, core, active, uncomment):
    original = inventory(source, uncomment)
    c, a = inventory(core, uncomment), inventory(active, uncomment)
    if len(c) != CORE_TARGETS or c + a != original:
        raise RuntimeError('Core/Active theorem inventory differs from canonical QAR.lean')
    if len(original) != len(set(original)):
        raise RuntimeError('Duplicate QAR target names')
    return len(c), len(a)


def plan(full: bool):
    source = QAR.read_bytes()
    split, reason = split_source(source)
    if full:
        split, reason = None, 'manual monolithic verification requested'
