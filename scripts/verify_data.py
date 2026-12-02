#!/usr/bin/env python3
"""Verify C94/CertData.lean and C94/CertDuals.lean against online-bin-packing-v4/certificate/."""

import argparse
from fractions import Fraction as F
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CERT_DIR = ROOT.parent / "publish_certs" / "online-bin-packing-v4" / "certificate"


def read_toks(cert_dir: Path, name: str):
    return [line.split() for line in (cert_dir / name).read_text().splitlines() if line.strip()]


def parse_pairs(text: str, def_name: str):
    m = re.search(rf"(?:^|\n)def {def_name}\b[^\n]*?:=\s*\[(.*?)\](?:\n|$)", text, re.S)
    assert m, f"Missing {def_name}"
    return [F(int(n), int(d)) for n, d in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--cert-dir",
        type=Path,
        default=DEFAULT_CERT_DIR,
        help="Path to online-bin-packing-v4/certificate from willk30/optimization-certificates",
    )
    args = ap.parse_args()
    cert_dir = args.cert_dir
    if not cert_dir.is_dir():
        sys.exit(
            f"Certificate directory not found: {cert_dir}. "
            "Pass --cert-dir pointing to online-bin-packing-v4/certificate from willk30/optimization-certificates."
        )

    cert_data = (ROOT / "C94" / "CertData.lean").read_text()
    cert_duals = (ROOT / "C94" / "CertDuals.lean").read_text()

    # 1. Verify bounds -> bL
    b_src = [F(v) for _, v in read_toks(cert_dir, "bounds")]
    b_lean = parse_pairs(cert_data, "bL")
    assert b_lean == b_src, f"bL mismatch: len {len(b_lean)} vs {len(b_src)}"

    # 2. Verify bands -> cL = [b[903]] + reversed(bands) + [0]
    c_src = [b_src[903]] + list(reversed([F(v) for v, in read_toks(cert_dir, "bands")])) + [F(0)]
    c_lean = parse_pairs(cert_data, "cL")
    assert c_lean == c_src, f"cL mismatch: len {len(c_lean)} vs {len(c_src)}"

    # 3. Verify reserves -> resL
    res_toks = read_toks(cert_dir, "reserves")
    assert [int(i) for i, _ in res_toks] == list(range(1, len(res_toks) + 1))
    r_src = [F(v) for _, v in res_toks]
    r_lean = parse_pairs(cert_data, "resL")
    assert r_lean == r_src, f"resL mismatch: len {len(r_lean)} vs {len(r_src)}"

    # 4. Verify proportions -> propL
    shares_src = {}
    for j_s, i_s, a_s in read_toks(cert_dir, "proportions"):
        shares_src.setdefault(int(j_s), []).append((int(i_s), F(a_s)))
    prop_lean = {}
    for line in cert_data.splitlines():
        mm = re.match(r"\s*\((\d+),\s*(\d+),\s*\[(.*?)\]\)(?:,|\])$", line)
        if mm:
            j = int(mm.group(1))
            D_j = int(mm.group(2))
            items = [tuple(map(int, x)) for x in re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", mm.group(3))]
            prop_lean[j] = (D_j, items)
    assert sorted(prop_lean.keys()) == sorted(shares_src.keys())
    for j, (D_j, items) in prop_lean.items():
        assert [(i, F(n, d)) for i, n, d, _ in items] == shares_src[j], f"propL mismatch at j={j}"
        assert sum(s for _, _, _, s in items) == D_j
        for i, n, d, s in items:
            assert n * D_j == s * d

    # 5. Verify duals -> dualsList
    duals_src = [tuple(map(F, r)) for r in read_toks(cert_dir, "duals")]
    duals_m = re.search(r"(?:^|\n)def dualsList\b[^\n]*?:=\s*\[(.*?)\n\]", cert_duals, re.S)
    assert duals_m, "Missing dualsList"
    rows = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩", duals_m.group(1))
    assert len(rows) == len(duals_src), f"dualsList len {len(rows)} vs {len(duals_src)}"
    duals_xy = []
    for idx, (row, src) in enumerate(zip(rows, duals_src)):
        xn, xd, yn, yd, un, ud, vn, vd, wn, wd, _k, _anc = map(int, row)
        assert (F(xn, xd), F(yn, yd), F(un, ud), F(vn, vd), F(wn, wd)) == src, f"duals mismatch at {idx}"
        duals_xy.append((F(xn, xd), F(yn, yd)))

    # 6. Verify tiny-weights -> tinyFList
    tw_src = {(F(x), F(y)): F(q) for x, y, q in read_toks(cert_dir, "tiny-weights")}
    tf_m = re.search(r"(?:^|\n)def tinyFList\b[^\n]*?:=\s*\[(.*?)\n\]", cert_duals, re.S)
    assert tf_m, "Missing tinyFList"
    tf_items = [(int(idx), F(int(fn), int(fd))) for idx, fn, fd in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", tf_m.group(1))]
    assert {duals_xy[idx]: fv for idx, fv in tf_items} == tw_src, "tinyFList mismatch vs tiny-weights"

    print(
        f"OK: bL={len(b_lean)}, cL={len(c_lean)}, resL={len(r_lean)}, "
        f"propL={len(prop_lean)} classes, dualsList={len(rows)} rows, tinyFList={len(tf_items)} factors"
    )


if __name__ == "__main__":
    main()
