#!/usr/bin/env python3
"""Generate exact G2 certificate data (C94/CertDuals.lean) for c94_palomar."""

from bisect import bisect_left
from fractions import Fraction as F
from functools import cmp_to_key
from math import gcd
from pathlib import Path
import argparse
import re
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.parent / "publish_certs" / "online-bin-packing-v4" / "certificate"

Rn = 201431855117992903200674131547545287965417
Rd = 128261399737095411415305145034022600000000
Bn = 1476182660244665564303158
Bd = 2318291742624454596892229
R_EXACT = F(Rn, Rd)
B_EXACT = F(Bn, Bd)
HALF = F(1, 2)
THIRD = F(1, 3)
ONE = F(1, 1)
SV = 1 << 40


def read_toks(path: Path):
    return [line.split() for line in path.read_text().splitlines() if line.strip()]


def load_cert(cert_dir: Path = CERT_DIR):
    if not cert_dir.is_dir():
        sys.exit(
            f"Certificate directory not found: {cert_dir}. "
            "Pass --cert-dir pointing to online-bin-packing-v4/certificate from willk30/optimization-certificates."
        )
    b_raw = [(int(j), F(val)) for j, val in read_toks(cert_dir / "bounds")]
    assert [j for j, _ in b_raw] == list(range(len(b_raw)))
    b = [val for _, val in b_raw]
    end = len(b) - 1  # 903

    res_rows = read_toks(cert_dir / "reserves")
    reserves = {int(i): F(q) for i, q in res_rows}

    shares = {}
    for j_s, i_s, a_s in read_toks(cert_dir / "proportions"):
        j, i = int(j_s), int(i_s)
        shares.setdefault(j, {})[i] = F(a_s)

    tiny_factors = {}
    for x_s, y_s, q_s in read_toks(cert_dir / "tiny-weights"):
        tiny_factors[(F(x_s), F(y_s))] = F(q_s)

    duals = [tuple(map(F, r)) for r in read_toks(cert_dir / "duals")]
    return b, end, reserves, shares, tiny_factors, duals


def anc_for_row(b, last_large, x, y):
    if y > THIRD:
        return 0
    neg = [-z for z in b]
    j = bisect_left(neg, -(1 - y) / 2)
    if j < 2 or j > last_large:
        return 0
    split = 1 - y - b[j - 1]
    if 1 - 2 * b[j - 1] <= x and b[j] < split < b[j - 1] and y <= b[j]:
        return j
    return 0


def parse_pair_list(text: str, def_name: str):
    m = re.search(rf"(?:^|\n)def {def_name}\b[^\n]*?:=\s*\[(.*?)\](?:\n|$)", text, re.S)
    assert m, f"Missing {def_name}"
    return [(int(n), int(d)) for n, d in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]


def build_events(b_raw, res_raw, prop_data, end):
    """Build events in Lean's exact unreduced representation and evKeyLe order."""
    events = []
    for j in range(2, end + 2):
        _D_j, items = prop_data[j]
        for idx_in_row, (i_ev, _, _, s_ev) in enumerate(items):
            if j == end + 1:
                vn, vd = res_raw[i_ev - 1]
            else:
                bpn, bpd = b_raw[j - 1]
                vn, vd = i_ev * bpn, bpd
            if vd < 2 * vn:
                ev_bpn, ev_bpd, is_sub = vd - vn, vd, False
            else:
                ev_bpn, ev_bpd, is_sub = vn, vd, True
            events.append((F(ev_bpn, ev_bpd), ev_bpn, ev_bpd, j, s_ev, is_sub, idx_in_row))
    events.sort(key=lambda t: (t[0], t[3], t[6]))
    return events


def bnb_int_nogcd(entries_int, cap_n, cap_d, bud_int, limit):
    """Exact replica of Lean's bnbGoInt (no Nat.gcd)."""
    if bud_int < 0:
        return -1, 0
    if not entries_int:
        return 0, 0
    n = len(entries_int)
    nodes = [0]
    max_bits = [max(cap_n.bit_length(), cap_d.bit_length(), bud_int.bit_length())]

    def walk(j, rn, rd, b_rem):
        nodes[0] += 1
        max_bits[0] = max(max_bits[0], rn.bit_length(), rd.bit_length(), b_rem.bit_length())
        if nodes[0] > limit:
            return False
        while j < n:
            sn, sd, v = entries_int[j]
            if rn * v * sd <= b_rem * sn * rd:
                return True
            if rn * sd <= sn * rd:
                j += 1
                continue
            cmax = (rn * sd - 1) // (rd * sn)
            for c in range(cmax, 0, -1):
                if c * v > b_rem:
                    return False
                if not walk(j + 1, rn * sd - c * sn * rd, rd * sd, b_rem - c * v):
                    return False
            j += 1
        return True

    ok = walk(0, cap_n, cap_d, bud_int)
    return (nodes[0] if ok else -1), max_bits[0]


def bnb_exact_nogcd(entries_ex, cap, bud, limit=500):
    """Exact replica of Lean's bnbGoExact (no Nat.gcd)."""
    if bud < 0:
        return -1, 0
    if not entries_ex:
        return 0, 0
    n = len(entries_ex)
    nodes = [0]
    max_bits = [0]

    def walk(j, rn, rd, bn, bd):
        nodes[0] += 1
        max_bits[0] = max(max_bits[0], rn.bit_length(), rd.bit_length(), bn.bit_length(), bd.bit_length())
        if nodes[0] > limit:
            return False
        while j < n:
            sn, sd, hn, hd = entries_ex[j]
            if rn * hn * bd * sd <= bn * hd * sn * rd:
                return True
            if rn * sd <= sn * rd:
                j += 1
                continue
            cmax = (rn * sd - 1) // (rd * sn)
            for c in range(cmax, 0, -1):
                if c * hn * bd > bn * hd:
                    return False
                if not walk(j + 1, rn * sd - c * sn * rd, rd * sd, bn * hd - c * hn * bd, bd * hd):
                    return False
            j += 1
        return True

    ok = walk(0, cap.numerator, cap.denominator, bud.numerator, bud.denominator)
    return (nodes[0] if ok else -1), max_bits[0]


def compute_exact_price_int_tail(tail_entries_int, cap):
    sizes_n = [sn for sn, _, _ in tail_entries_int]
    sizes_d = [sd for _, sd, _ in tail_entries_int]
    vals = [v for _, _, v in tail_entries_int]
    n = len(vals)
    rn, rd = cap.numerator, cap.denominator
    gr = 0
    for sn, sd, v in zip(sizes_n, sizes_d, vals):
        if sn * rd < rn * sd:
            c = (rn * sd - 1) // (rd * sn)
            gr += c * v
            nrn = rn * sd - c * sn * rd
            nrd = rd * sd
            g = gcd(nrn, nrd)
            rn, rd = nrn // g, nrd // g
    best = [gr]

    def walk(j, rn, rd, acc):
        if acc > best[0]:
            best[0] = acc
        while j < n:
            sn, sd, v = sizes_n[j], sizes_d[j], vals[j]
            if rn * v * sd <= (best[0] - acc) * sn * rd:
                return
            if rn * sd <= sn * rd:
                j += 1
                continue
            cmax = (rn * sd - 1) // (rd * sn)
            for c in range(cmax, 0, -1):
                nrn = rn * sd - c * sn * rd
                nrd = rd * sd
                g = gcd(nrn, nrd)
                walk(j + 1, nrn // g, nrd // g, acc + c * v)
            j += 1

    walk(0, cap.numerator, cap.denominator, 0)
    return best[0]


def make_split_hints(entries_int, cap, bud_int):
    head = [e for e in entries_int if e[1] * cap.numerator <= 3 * e[0] * cap.denominator]
    tail = [e for e in entries_int if e[1] * cap.numerator > 3 * e[0] * cap.denominator]
    if not head or not tail:
        return None
    combos = [(cap, bud_int)]
    for i, (s1n, s1d, v1) in enumerate(head):
        s1 = F(s1n, s1d)
        if s1 < cap:
            if bud_int - v1 < 0:
                return None
            combos.append((cap - s1, bud_int - v1))
            for j in range(i, len(head)):
                s2n, s2d, v2 = head[j]
                s2 = F(s2n, s2d)
                if s1 + s2 < cap:
                    if bud_int - v1 - v2 < 0:
                        return None
                    combos.append((cap - s1 - s2, bud_int - v1 - v2))
    t0n, t0d, t0v = tail[0]
    failing = [(r, bb) for r, bb in combos if r * t0v * t0d > bb * t0n]
    if not failing:
        return [], 0, 0
    failing.sort(key=lambda x: x[0], reverse=True)
    hints = []
    tot_nodes = 0
    max_bits = 0
    while failing:
        r_max = failing[0][0]
        u_val = compute_exact_price_int_tail(tail, r_max)
        covered = [c for c in failing if c[1] >= u_val]
        if not covered:
            return None
        u_bud = min(c[1] for c in covered)
        tail_fit = [e for e in tail if e[0] * r_max.denominator < r_max.numerator * e[1]]
        nd, mb = bnb_int_nogcd(tail_fit, r_max.numerator, r_max.denominator, u_bud, limit=50000)
        if nd < 0:
            return None
        tot_nodes += nd
        max_bits = max(max_bits, mb)
        hints.append((r_max.numerator, r_max.denominator, u_bud))
        failing = [c for c in failing if c[1] < u_val]
    return hints, tot_nodes, max_bits


def compute_initial_pq(b, end, reserves):
    text = (ROOT / "C94" / "CertData.lean").read_text()
    b_raw = parse_pair_list(text, "bL")
    res_raw = parse_pair_list(text, "resL")
    assert [F(n, d) for n, d in b_raw] == b
    assert [F(n, d) for n, d in res_raw] == [reserves[i] for i in range(1, len(res_raw) + 1)]
    prop_data = {}
    for line in text.splitlines():
        mm = re.match(r'\s*\((\d+),\s*(\d+),\s*\[(.*?)\]\)(?:,|\])$', line)
        if mm:
            j = int(mm.group(1))
            D_j = int(mm.group(2))
            items = [tuple(map(int, x)) for x in re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)', mm.group(3))]
            prop_data[j] = (D_j, items)
    assert sorted(prop_data.keys()) == list(range(2, end + 2))

    cls_init = {}
    for j in range(2, end + 2):
        D_j, items = prop_data[j]
        M_j = D_j if j == end + 1 else sum(i * s for i, _, _, s in items)
        P_j = 0
        Q_j = 0
        if j == end + 1:
            for i, _, _, s in items:
                vn, vd = res_raw[i - 1]
                Q_j += s
                if not (vd < 2 * vn):
                    P_j += s
        else:
            bpn, bpd = b_raw[j - 1]
            for i, _, _, s in items:
                vn = i * bpn
                Q_j += s
                if not (bpd < 2 * vn):
                    P_j += s
        cls_init[j] = [M_j, P_j, Q_j]
    return b_raw, res_raw, prop_data, cls_init


def cmp_int_desc(a, b):
    d = b[2] * b[1] * a[0] - a[2] * a[1] * b[0]
    return -1 if d < 0 else (1 if d > 0 else 0)


def cmp_ex_desc(a, b):
    d = b[2] * b[1] * a[3] * a[0] - a[2] * a[1] * b[3] * b[0]
    return -1 if d < 0 else (1 if d > 0 else 0)


def solve_all(b, end, reserves, shares, tiny_factors, duals, prop_data, cls_init, events):
    last_large = b.index(THIRD)  # 342
    neg = [-z for z in b]

    pq = {j: [cls_init[j][1], cls_init[j][2]] for j in range(2, end + 2)}
    M_map = {j: cls_init[j][0] for j in range(2, end + 2)}

    pos = 0
    rows_meta = []
    tiny_f_list = []
    exact_calls = []
    split_hints_list = []
    row_nodes = [0] * len(duals)

    cnt_int = cnt_exact = cnt_split = 0
    tot_split_hints = 0
    max_int_nodes = max_exact_nodes = max_split_call_nodes = 0
    max_int_bits = max_exact_bits = max_split_bits = 0

    for idx, (x, y, u, v, w) in enumerate(duals):
        k = bisect_left(neg, -x)
        if y <= b[end]:
            assert k == 904
        else:
            assert 2 <= k <= 903 and b[k] <= x and y <= b[k - 1]

        while pos < len(events) and events[pos][0] <= x:
            _, _, _, j_ev, s_ev, is_sub, _ = events[pos]
            if not is_sub:
                pq[j_ev][0] += s_ev
            else:
                pq[j_ev][1] -= s_ev
            pos += 1

        anc = anc_for_row(b, last_large, x, y)
        rows_meta.append((x, y, u, v, w, k, anc))

        if (x, y) in tiny_factors:
            f_val = tiny_factors[(x, y)]
            tiny_f_list.append((idx, f_val.numerator, f_val.denominator))
            fn, fd = f_val.numerator, f_val.denominator
        else:
            f_val = ONE
            fn, fd = 1, 1

        # Exact Lean integer formulas for 40-bit int mode & exact fallback
        wn, wd = w.numerator, w.denominator
        P9, Q9 = pq[end + 1]
        M9 = M_map[end + 1]
        tn_raw = fn * (P9 * (wd - wn) + Q9 * wn) * Bd
        td_raw = fd * M9 * wd * Bn
        gD = gcd(tn_raw, td_raw)
        Dn, Dd = tn_raw // gD, td_raw // gD
        Dint = (SV * tn_raw + td_raw - 1) // td_raw
        Dint_red = (SV * Dn + Dd - 1) // Dd
        assert Dint == Dint_red

        wLo = (SV * wn) // wd
        wHi = (SV * wn + wd - 1) // wd

        # Exact D_eff as Fraction for exact mode fallback
        rho_ex = F(Dn, Dd)
        assert Rn * Dd >= Dn * Rd
        bud_int_u = (Rn * SV - Dint * Rd) // Rd

        yn, yd = y.numerator, y.denominator
        assert Rn * yd * SV >= (yd * SV + yn * Dint) * Rd
        bud_int_g = (Rn * yd * SV - (yd * SV + yn * Dint) * Rd) // (Rd * yd)

        # Build int-mode proxy lists in exact descending-j scan order (j = 903 .. 2)
        u_int_spec = []
        g_int_spec = []
        for j in range(end, 1, -1):
            bjn, bjd = b[j].numerator, b[j].denominator
            P, Q = pq[j]
            M = M_map[j]
            wUse = wHi if P <= Q else wLo
            num_sv = P * (SV - wUse) + Q * wUse
            if j == k and k <= last_large:
                if b[k] == x:
                    u_int_spec.append((bjn, bjd, SV * v.numerator, v.denominator))
                else:
                    u_int_spec.append((bjn, bjd, SV * u.numerator, u.denominator))
                    u_int_spec.append((x.numerator, x.denominator, SV * v.numerator, v.denominator))
                g_int_spec.append((bjn, bjd, SV * u.numerator, u.denominator))
            elif anc > 0 and j == anc:
                bj = b[anc]
                dj = shares[anc][2]
                gs = 1 - y - b[anc - 1]
                beta = (1 - w) * (gs - bj)
                lz = (1 - dj * beta) / (1 + dj)
                hz = lz + beta
                u_int_spec.append((bjn, bjd, SV * lz.numerator, lz.denominator))
                u_int_spec.append((gs.numerator, gs.denominator, SV * hz.numerator, hz.denominator))
            else:
                u_int_spec.append((bjn, bjd, num_sv, M))
                if j >= k:
                    g_int_spec.append((bjn, bjd, num_sv, M))
        u_int_spec.append((1, 2, wHi, 1))

        def filter_int(spec, cap_n, cap_d):
            bestV = 0
            kept = []
            for sn, sd, pNum, pDen in spec:
                if sn * cap_d < cap_n * sd:
                    if pNum * sd > pDen * (bestV * sd + Dint * sn):
                        md = pDen * sd
                        vNew = (pNum * sd - pDen * Dint * sn + md - 1) // md
                        kept.append((sn, sd, vNew))
                        bestV = vNew
            return sorted(kept, key=cmp_to_key(cmp_int_desc))

        def exact_items(is_gap):
            def charge(jj):
                return F(pq[jj][0] * (wd - wn) + pq[jj][1] * wn, M_map[jj] * wd)

            items = []
            for j in range(end, 1, -1):
                if is_gap and j < k:
                    continue
                bj = b[j]
                if j == k and k <= last_large:
                    if is_gap:
                        items.append((bj, u))
                    else:
                        if bj == x:
                            items.append((bj, v))
                        else:
                            items.append((bj, u))
                            items.append((x, v))
                elif (not is_gap) and anc > 0 and j == anc:
                    dj = shares[anc][2]
                    gs = 1 - y - b[anc - 1]
                    beta = (1 - w) * (gs - bj)
                    lz = (1 - dj * beta) / (1 + dj)
                    items.append((bj, lz))
                    items.append((gs, lz + beta))
                else:
                    items.append((bj, charge(j)))
            if not is_gap:
                items.append((HALF, w))
            return items

        tasks = [(False, u_int_spec, ONE, bud_int_u, R_EXACT - rho_ex)]
        if k <= end:
            tasks.append((True, g_int_spec, y, bud_int_g, R_EXACT - 1 - y * rho_ex))
        else:
            assert 1 + y * rho_ex <= R_EXACT

        for is_gap, spec, cap, bud_int, bud_ex in tasks:
            ents = filter_int(spec, cap.numerator, cap.denominator)
            if not ents:
                assert bud_int >= 0
                cnt_int += 1
                continue
            for i_e in range(len(ents) - 1):
                assert ents[i_e][2] * ents[i_e][1] * ents[i_e + 1][0] >= ents[i_e + 1][2] * ents[i_e + 1][1] * ents[i_e][0]

            nd, ib = bnb_int_nogcd(ents, cap.numerator, cap.denominator, bud_int, limit=300)
            if nd >= 0:
                cnt_int += 1
                max_int_nodes = max(max_int_nodes, nd)
                max_int_bits = max(max_int_bits, ib)
                row_nodes[idx] += nd
            elif len(ents) <= 6:
                best = F(0)
                raw = []
                for s, h in exact_items(is_gap):
                    if s < cap:
                        surp = h - s * rho_ex
                        if surp > best:
                            raw.append((s, surp))
                            best = surp
                ex_ent = sorted(
                    [(s.numerator, s.denominator, val.numerator, val.denominator) for s, val in raw],
                    key=cmp_to_key(cmp_ex_desc),
                )
                en, eb = bnb_exact_nogcd(ex_ent, cap, bud_ex, limit=500)
                assert en >= 0, (idx, is_gap, len(raw), en)
                cnt_exact += 1
                max_exact_nodes = max(max_exact_nodes, en)
                max_exact_bits = max(max_exact_bits, eb)
                exact_calls.append((idx, is_gap))
                row_nodes[idx] += en
            else:
                res = make_split_hints(ents, cap, bud_int)
                assert res is not None, (idx, is_gap, len(ents))
                hints, snd, smb = res
                cnt_split += 1
                tot_split_hints += len(hints)
                max_split_call_nodes = max(max_split_call_nodes, snd)
                max_split_bits = max(max_split_bits, smb)
                split_hints_list.append((idx, is_gap, hints))
                row_nodes[idx] += snd

    stats = {
        "cnt_int": cnt_int,
        "max_int_nodes": max_int_nodes,
        "max_int_bits": max_int_bits,
        "cnt_exact": cnt_exact,
        "max_exact_nodes": max_exact_nodes,
        "max_exact_bits": max_exact_bits,
        "cnt_split": cnt_split,
        "tot_split_hints": tot_split_hints,
        "max_split_call_nodes": max_split_call_nodes,
        "max_split_bits": max_split_bits,
    }
    return rows_meta, tiny_f_list, exact_calls, split_hints_list, row_nodes, stats


def trace_checkpoints(cls_init, duals, events, cutoffs, end):
    pq = {j: [cls_init[j][1], cls_init[j][2]] for j in range(2, end + 2)}
    pos = 0
    snaps = {}
    cut_set = set(cutoffs)
    for idx, (x, y, _u, _v, _w) in enumerate(duals):
        if idx in cut_set:
            prev_yn, prev_yd = (0, 1) if idx == 0 else (duals[idx - 1][1].numerator, duals[idx - 1][1].denominator)
            snaps[idx] = {
                "startIdx": idx,
                "evIdx": pos,
                "prevYn": prev_yn,
                "prevYd": prev_yd,
                "clsPQ": [(pq[j][0], pq[j][1]) for j in range(end, 1, -1)],
                "tinyPQ": (pq[end + 1][0], pq[end + 1][1]),
            }
        while pos < len(events) and events[pos][0] <= x:
            _, _, _, j_ev, s_ev, is_sub, _ = events[pos]
            if not is_sub:
                pq[j_ev][0] += s_ev
            else:
                pq[j_ev][1] -= s_ev
            pos += 1
    if len(duals) in cut_set:
        idx = len(duals)
        snaps[idx] = {
            "startIdx": idx,
            "evIdx": pos,
            "prevYn": duals[-1][1].numerator,
            "prevYd": duals[-1][1].denominator,
            "clsPQ": [(pq[j][0], pq[j][1]) for j in range(end, 1, -1)],
            "tinyPQ": (pq[end + 1][0], pq[end + 1][1]),
        }
    return snaps


def choose_balanced_cutoffs(row_nodes, exact_calls, k_chunks=5):
    ex_set = {i for i, _ in exact_calls}
    weights = [row_nodes[i] + (140 if i in ex_set else 90) for i in range(len(row_nodes))]
    weights[0] += 1500
    tot = sum(weights)
    targets = [tot * (m / k_chunks) for m in range(1, k_chunks)]
    cuts = []
    acc = 0
    ti = 0
    for i, wt in enumerate(weights):
        acc += wt
        while ti < k_chunks - 1 and acc >= targets[ti] and i + 1 < len(weights):
            if not cuts or cuts[-1] < i + 1:
                cuts.append(i + 1)
            ti += 1
    assert len(cuts) == k_chunks - 1
    return cuts


def partition_subchunks(a, b_end, row_nodes, ex_set, max_rows=85, max_ex=65, max_nodes=22000):
    pts = [a]
    cur = a
    while cur < b_end:
        nxt = cur
        r_cnt = 0
        ex_cnt = 0
        nd_cnt = 0
        while nxt < b_end:
            nd = row_nodes[nxt]
            ex = 1 if nxt in ex_set else 0
            assert nd <= max_nodes, f"Single row {nxt} has {nd} nodes > {max_nodes}"
            if r_cnt + 1 > max_rows or ex_cnt + ex > max_ex or (nd_cnt + nd > max_nodes and r_cnt > 0):
                break
            r_cnt += 1
            ex_cnt += ex
            nd_cnt += nd
            nxt += 1
        pts.append(nxt)
        cur = nxt
    return pts


def format_chunk_pt(name: str, snap: dict):
    out = [
        f"def {name} : ChunkPt where",
        f"  startIdx := {snap['startIdx']}",
        f"  evIdx := {snap['evIdx']}",
        f"  prevYn := {snap['prevYn']}",
        f"  prevYd := {snap['prevYd']}",
        "  clsPQ := [",
    ]
    cls_pq = snap["clsPQ"]
    for off in range(0, len(cls_pq), 25):
        chunk = cls_pq[off : off + 25]
        suffix = "," if off + 25 < len(cls_pq) else ""
        out.append("    " + ", ".join(f"({p},{q_v})" for p, q_v in chunk) + suffix)
    out.append("  ]")
    tp = snap["tinyPQ"]
    out.append(f"  tinyPQ := ({tp[0]}, {tp[1]})")
    return out


def write_cert_duals(out_path: Path, rows_meta, tiny_f_list, exact_calls, split_hints_list,
                     cuts, snaps, events, b_raw, prop_data, cls_init, end):
    lines = [
        "module",
        "",
        "public import Init",
        "",
        "/-! Exact G2 certificate data generated from `online-bin-packing-v4/certificate/`",
        "by `scripts/gen_g2_cert.py`. Verified against the source files by `scripts/verify_data.py`. -/",
        "",
        "@[expose] public section",
        "",
        "namespace C94.Cert",
        "",
        "set_option maxRecDepth 200000",
        "",
        "structure DualRow where",
        "  xn : Nat",
        "  xd : Nat",
        "  yn : Nat",
        "  yd : Nat",
        "  un : Nat",
        "  ud : Nat",
        "  vn : Nat",
        "  vd : Nat",
        "  wn : Nat",
        "  wd : Nat",
        "  k : Nat",
        "  anc : Nat",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "structure ClassSt where",
        "  j : Nat",
        "  bjn : Nat",
        "  bjd : Nat",
        "  ubn : Nat",
        "  ubd : Nat",
        "  dn : Nat",
        "  dd : Nat",
        "  M : Nat",
        "  P : Nat",
        "  Q : Nat",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "structure SweepState where",
        "  blocks : List (Nat × List ClassSt)",
        "  tiny : ClassSt",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "structure ChunkPt where",
        "  startIdx : Nat",
        "  evIdx : Nat",
        "  prevYn : Nat",
        "  prevYd : Nat",
        "  clsPQ : List (Nat × Nat)",
        "  tinyPQ : Nat × Nat",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "structure EvItem where",
        "  bpn : Nat",
        "  bpd : Nat",
        "  j : Nat",
        "  s : Nat",
        "  isSub : Bool",
        "  deriving Repr, BEq, DecidableEq",
        "",
        "def dualsList : List DualRow := [",
    ]
    for i, (x, y, u, v, w, k, anc) in enumerate(rows_meta):
        comma = "," if i + 1 < len(rows_meta) else ""
        lines.append(
            f"  ⟨{x.numerator},{x.denominator},{y.numerator},{y.denominator},"
            f"{u.numerator},{u.denominator},{v.numerator},{v.denominator},"
            f"{w.numerator},{w.denominator},{k},{anc}⟩{comma}"
        )
    lines.append("]")
    lines.append("")
    lines.append("def tinyFList : List (Nat × Nat × Nat) := [")
    lines.append("  " + ", ".join(f"({idx}, {fn}, {fd})" for idx, fn, fd in tiny_f_list))
    lines.append("]")
    lines.append("")
    lines.append("def exactCalls : List (Nat × Bool) := [")
    for off in range(0, len(exact_calls), 25):
        chunk = exact_calls[off : off + 25]
        suffix = "," if off + 25 < len(exact_calls) else ""
        lines.append("  " + ", ".join(f"({idx}, {'true' if ig else 'false'})" for idx, ig in chunk) + suffix)
    lines.append("]")
    lines.append("")
    lines.append("def splitHintsList : List (Nat × Bool × List (Nat × Nat × Nat)) := [")
    for i, (idx, ig, hints) in enumerate(split_hints_list):
        comma = "," if i + 1 < len(split_hints_list) else ""
        hs = ", ".join(f"({rn}, {rd}, {ub})" for rn, rd, ub in hints)
        lines.append(f"  ({idx}, {'true' if ig else 'false'}, [{hs}]){comma}")
    lines.append("]")
    lines.append("")
    lines.append("def evListData : List EvItem := [")
    ev_strs = [
        f"⟨{bpn},{bpd},{j_ev},{s_ev},{'true' if is_sub else 'false'}⟩"
        for _, bpn, bpd, j_ev, s_ev, is_sub, _ in events
    ]
    for off in range(0, len(ev_strs), 12):
        chunk = ev_strs[off : off + 12]
        suffix = "," if off + 12 < len(ev_strs) else ""
        lines.append("  " + ", ".join(chunk) + suffix)
    lines.append("]")
    lines.append("")

    cls_entries = []
    for j in range(end, 1, -1):
        D_j, items = prop_data[j]
        bjn, bjd = b_raw[j]
        ubn, ubd = b_raw[j - 1]
        dn = sum(s for i, _, _, s in items if i == 2) if j <= 342 else 0
        dd = D_j if j <= 342 else 1
        M_j, P_j, Q_j = cls_init[j]
        cls_entries.append(f"⟨{j},{bjn},{bjd},{ubn},{ubd},{dn},{dd},{M_j},{P_j},{Q_j}⟩")
    blocks = [cls_entries[off : off + 30] for off in range(0, len(cls_entries), 30)]
    min_js = [end - off - (len(blk) - 1) for off, blk in zip(range(0, len(cls_entries), 30), blocks)]
    lines.append("def initSweepData : SweepState where")
    lines.append("  blocks := [")
    for bi, (mj, blk) in enumerate(zip(min_js, blocks)):
        lines.append(f"    ({mj}, [")
        for off in range(0, len(blk), 5):
            chunk = blk[off : off + 5]
            suffix = "," if off + 5 < len(blk) else ""
            lines.append("      " + ", ".join(chunk) + suffix)
        blk_comma = "," if bi + 1 < len(blocks) else ""
        lines.append(f"    ]){blk_comma}")
    lines.append("  ]")
    M_t, P_t, Q_t = cls_init[end + 1]
    lines.append(f"  tiny := ⟨904,0,1,0,1,0,1,{M_t},{P_t},{Q_t}⟩")
    lines.append("")
    lines.append(f"def chunkCuts : List Nat := [{', '.join(map(str, cuts))}]")
    lines.append("")
    for ci, c in enumerate(cuts + [len(rows_meta)], start=1):
        lines.extend(format_chunk_pt(f"chkPt{ci}", snaps[c]))
        lines.append("")
    lines.append("end C94.Cert")
    out_path.write_text("\n".join(lines) + "\n")


def write_check_files(cuts, subchunk_lists, snaps, total_rows):
    bounds = [0] + cuts + [total_rows]
    for ci in range(len(subchunk_lists)):
        pts = subchunk_lists[ci]
        a, b_end = bounds[ci], bounds[ci + 1]
        lines = [
            "module",
            "",
            "public import C94.PricingCert",
            "",
            "/-!",
            f"# C94 G2 Certificate — Kernel Check Chunk {ci}",
            "",
            f"Verifies rows `[{a}, {b_end})` across {len(pts) - 1} balanced sub-chunks using `decide +kernel`.",
            "-/",
            "",
            "@[expose] public section",
            "",
            "namespace C94.Cert",
            "",
            "set_option maxRecDepth 200000",
            "",
        ]
        if ci == 0:
            lines.extend([
                "theorem checkAllRowsOK_ok : checkAllRowsOK = true := by decide +kernel",
                "",
                "theorem checkEventsOK_ok : checkEventsOK = true := by decide +kernel",
                "",
                "theorem evList_eq_data_ok : evListEq evList evListData = true := by decide +kernel",
                "",
                "theorem initSweep_eq_data_ok : sweepStateEq initSweepState initSweepData = true := by decide +kernel",
                "",
                "theorem evList_eq_data : evList = evListData := evListEq_eq _ _ evList_eq_data_ok",
                "",
                "theorem initSweep_eq_data : initSweepState = initSweepData := sweepStateEq_eq _ _ initSweep_eq_data_ok",
                "",
            ])
        m = len(pts) - 1
        mid_names = []
        for si in range(1, m):
            nm = f"cp{ci}_{si}"
            mid_names.append(nm)
            lines.extend(format_chunk_pt(nm, snaps[pts[si]]))
            lines.append("")
        lines.append(f"def midPts{ci} : List ChunkPt := [{', '.join(mid_names)}]")
        lines.append("")
        start_name = "cp0Data" if ci == 0 else f"chkPt{ci}"
        end_name = f"chkPt{ci + 1}"
        pt_names = [start_name] + mid_names + [end_name]
        for si in range(m):
            lines.append(
                f"theorem sub{ci}_{si}_ok : checkG2ChunkFast {pt_names[si]} {pt_names[si + 1]} = true := by decide +kernel"
            )
        lines.append("")
        lines.append("end C94.Cert")
        out_p = ROOT / "C94" / f"CertG2Check{ci}.lean"
        out_p.write_text("\n".join(lines) + "\n")
        txt = out_p.read_text()
        print(f"Wrote {out_p}: {len(txt)} bytes ({len(txt)/1024:.1f} KiB), {len(txt.splitlines())} lines, {m} subchunks")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument(
        "--cert-dir",
        type=Path,
        default=CERT_DIR,
        help="Path to online-bin-packing-v4/certificate from willk30/optimization-certificates",
    )
    args = ap.parse_args()

    t0 = time.time()
    b, end, reserves, shares, tiny_factors, duals = load_cert(args.cert_dir)
    b_raw, res_raw, prop_data, cls_init = compute_initial_pq(b, end, reserves)
    events = build_events(b_raw, res_raw, prop_data, end)
    rows_meta, tiny_f_list, exact_calls, split_hints_list, row_nodes, stats = solve_all(
        b, end, reserves, shares, tiny_factors, duals, prop_data, cls_init, events
    )
    cuts = choose_balanced_cutoffs(row_nodes, exact_calls)
    ex_set = {i for i, _ in exact_calls}
    bounds = [0] + cuts + [len(duals)]
    subchunk_lists = [
        partition_subchunks(bounds[ci], bounds[ci + 1], row_nodes, ex_set)
        for ci in range(len(bounds) - 1)
    ]
    all_cuts = sorted({pt for pts in subchunk_lists for pt in pts[1:]})
    chunk_work = [sum(row_nodes[a:b_i]) for a, b_i in zip(bounds[:-1], bounds[1:])]
    chunk_rows = [b_i - a for a, b_i in zip(bounds[:-1], bounds[1:])]
    print(f"Solved in {time.time() - t0:.2f}s: {stats}")
    print(f"cuts={cuts}, chunk_rows={chunk_rows}, chunk_node_work={chunk_work}")
    print(f"total subchunks = {sum(len(pts) - 1 for pts in subchunk_lists)}")
    for ci, pts in enumerate(subchunk_lists):
        desc = [f"[{pts[k]},{pts[k+1]}):r={pts[k+1]-pts[k]},ex={sum(1 for j in range(pts[k],pts[k+1]) if j in ex_set)},nd={sum(row_nodes[pts[k]:pts[k+1]])}" for k in range(len(pts)-1)]
        print(f"  Chunk {ci}: " + "; ".join(desc))

    if args.dry_run:
        return

    snaps = trace_checkpoints(cls_init, duals, events, all_cuts, end)
    out_path = ROOT / "C94" / "CertDuals.lean"
    write_cert_duals(out_path, rows_meta, tiny_f_list, exact_calls, split_hints_list,
                     cuts, snaps, events, b_raw, prop_data, cls_init, end)
    txt = out_path.read_text()
    print(f"Wrote {out_path}: {len(txt)} bytes ({len(txt)/1024:.1f} KiB), {len(txt.splitlines())} lines")
    write_check_files(cuts, subchunk_lists, snaps, len(duals))


if __name__ == "__main__":
    main()
