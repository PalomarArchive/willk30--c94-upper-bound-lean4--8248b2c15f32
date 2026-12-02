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
    """Exact replica of Lean's bnbGoInt (no Nat.gcd); returns (nodes_or_-1, max_bits, iters)."""
    if bud_int < 0:
        return -1, 0, 0
    if not entries_int:
        return 0, 0, 0
    n = len(entries_int)
    nodes = [0]
    iters = [0]
    max_bits = [max(cap_n.bit_length(), cap_d.bit_length(), bud_int.bit_length())]

    def walk(j, rn, rd, b_rem):
        nodes[0] += 1
        max_bits[0] = max(max_bits[0], rn.bit_length(), rd.bit_length(), b_rem.bit_length())
        if nodes[0] > limit:
            return False
        while j < n:
            iters[0] += 1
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
    return (nodes[0] if ok else -1), max_bits[0], iters[0]


def lean_fast_sort_int(xs):
    """Exact replica of Lean's `fastSort rateIntLe 9 xs`."""
    def rate_int_le(a, b):
        return b[2] * b[1] * a[0] <= a[2] * a[1] * b[0]

    def merge_aux(x, xs_tail, ms, ys):
        if not ys:
            return [x] + xs_tail
        if rate_int_le(x, ys[0]):
            return [x] + ms(ys)
        return [ys[0]] + merge_aux(x, xs_tail, ms, ys[1:])

    def merge_sorted(xs1, ys1):
        if not xs1:
            return ys1
        return merge_aux(xs1[0], xs1[1:], lambda ys2: merge_sorted(xs1[1:], ys2), ys1)

    def merge_pairs(ls):
        if len(ls) <= 1:
            return ls
        return [merge_sorted(ls[0], ls[1])] + merge_pairs(ls[2:])

    ls = [[x] for x in xs]
    for _ in range(9):
        if not ls:
            return []
        if len(ls) == 1:
            return ls[0]
        ls = merge_pairs(ls)
    return [x for sub in ls for x in sub]


def split_hint_cuts(filt, rn, rd, hb, max_part_iters=25000):
    """Return incremental `bnbGoIntTake` cut indices `[0, ..., stop_idx]` if total iters > max_part_iters."""
    costs = []
    stop_idx = len(filt)
    for i, (sn, sd, val) in enumerate(filt):
        rn_sd = rn * sd
        sn_rd = sn * rd
        if rn_sd * val <= hb * sn_rd:
            costs.append(1)
            stop_idx = i
            break
        if rn_sd <= sn_rd:
            costs.append(1)
            continue
        cmax = (rn_sd - 1) // sn_rd
        it = 1
        for c in range(cmax, 0, -1):
            cv = c * val
            assert cv <= hb
            nd, _, sub_it = bnb_int_nogcd(filt[i + 1 :], rn_sd - c * sn_rd, rd * sd, hb - cv, limit=50000)
            assert nd >= 0
            it += sub_it
        costs.append(it)
    tot_iters = sum(costs)
    if tot_iters <= max_part_iters:
        return None, tot_iters
    cuts = [0]
    acc = 0
    for i, c in enumerate(costs):
        if i == stop_idx:
            cuts.append(i)
            break
        if acc + c > max_part_iters and i > cuts[-1]:
            cuts.append(i)
            acc = c
        else:
            acc += c
    if stop_idx == len(filt):
        cuts.append(len(filt))
    return cuts, tot_iters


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
        return [], 0, 0, 0
    failing.sort(key=lambda x: x[0], reverse=True)
    hints = []
    tot_nodes = 0
    tot_iters = 0
    max_bits = 0
    while failing:
        r_max = failing[0][0]
        u_val = compute_exact_price_int_tail(tail, r_max)
        covered = [c for c in failing if c[1] >= u_val]
        if not covered:
            return None
        u_bud = min(c[1] for c in covered)
        tail_fit = [e for e in tail if e[0] * r_max.denominator < r_max.numerator * e[1]]
        nd, mb, it = bnb_int_nogcd(tail_fit, r_max.numerator, r_max.denominator, u_bud, limit=50000)
        if nd < 0:
            return None
        tot_nodes += nd
        tot_iters += it
        max_bits = max(max_bits, mb)
        hints.append((r_max.numerator, r_max.denominator, u_bud))
        failing = [c for c in failing if c[1] < u_val]
    return hints, tot_nodes, tot_iters, max_bits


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
    row_iters = [0] * len(duals)
    row2321_data = {}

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
            return lean_fast_sort_int(kept)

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

            nd, ib, it = bnb_int_nogcd(ents, cap.numerator, cap.denominator, bud_int, limit=300)
            if nd >= 0:
                cnt_int += 1
                max_int_nodes = max(max_int_nodes, nd)
                max_int_bits = max(max_int_bits, ib)
                row_nodes[idx] += nd
                row_iters[idx] += it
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
                hints, snd, sit, smb = res
                cnt_split += 1
                tot_split_hints += len(hints)
                max_split_call_nodes = max(max_split_call_nodes, snd)
                max_split_bits = max(max_split_bits, smb)
                split_hints_list.append((idx, is_gap, hints))
                row_nodes[idx] += snd
                row_iters[idx] += sit
                if idx == len(duals) - 1:
                    tail_sorted = [
                        e for e in ents if not (e[1] * cap.numerator <= 3 * e[0] * cap.denominator)
                    ]
                    key = "G" if is_gap else "U"
                    row2321_data[f"tail{key}"] = tail_sorted
                    row2321_data[f"hints{key}"] = hints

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
        "max_row_iters": max(row_iters[:-1]) if len(row_iters) > 1 else max(row_iters),
    }
    return rows_meta, tiny_f_list, exact_calls, split_hints_list, row_nodes, row_iters, row2321_data, stats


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


def partition_base_spans(a, b_end, row_nodes, max_rows=100, max_nodes=15000):
    pts = [a]
    cur = a
    while cur < b_end:
        nxt = cur
        r_cnt = 0
        nd_cnt = 0
        while nxt < b_end:
            nd = row_nodes[nxt]
            if r_cnt > 0 and (r_cnt + 1 > max_rows or nd_cnt + nd > max_nodes):
                break
            r_cnt += 1
            nd_cnt += nd
            nxt += 1
        pts.append(nxt)
        cur = nxt
    return pts


def partition_slices(ba, bb, row_nodes, row_iters, ex_set,
                     max_rows=15, max_ex=10, max_nodes=1500, max_iters=20000):
    pts = [ba]
    cur = ba
    while cur < bb:
        nxt = cur
        r_cnt = 0
        ex_cnt = 0
        nd_cnt = 0
        it_cnt = 0
        while nxt < bb:
            nd = row_nodes[nxt]
            it = row_iters[nxt]
            ex = 1 if nxt in ex_set else 0
            if r_cnt > 0 and (
                r_cnt + 1 > max_rows
                or ex_cnt + ex > max_ex
                or nd_cnt + nd > max_nodes
                or it_cnt + it > max_iters
            ):
                break
            r_cnt += 1
            ex_cnt += ex
            nd_cnt += nd
            it_cnt += it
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


def _write_if_changed(path: Path, text: str):
    if path.exists() and path.read_text() == text:
        return False
    path.write_text(text)
    return True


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
    _write_if_changed(out_path, "\n".join(lines) + "\n")


def format_triple_list(name: str, triples, per_line: int = 12):
    if not triples:
        return [f"def {name} : List (Nat × Nat × Nat) := []"]
    out = [f"def {name} : List (Nat × Nat × Nat) := ["]
    for off in range(0, len(triples), per_line):
        chunk = triples[off : off + per_line]
        suffix = "," if off + per_line < len(triples) else ""
        out.append("  " + ", ".join(f"({a}, {b}, {c})" for a, b, c in chunk) + suffix)
    out.append("]")
    return out


def _emit_split_hint(tail_def: str, filt_name: str, filt_eq_nm: str, hint_thm_name: str, h, tail_val, lines):
    rn, rd, ub = h
    filt = [e for e in tail_val if e[0] * rd < rn * e[1]]
    h_cuts, _ = split_hint_cuts(filt, rn, rd, ub, max_part_iters=25000)
    if h_cuts is None:
        lines.append(
            f"theorem {hint_thm_name} : checkSplitHint {tail_def} ({rn}, {rd}, {ub}) = true := by decide +kernel"
        )
        lines.append("")
        return
    lines.extend(format_triple_list(filt_name, filt))
    lines.append("")
    lines.append(
        f"theorem {filt_eq_nm} : (filtHintTail {tail_def} ({rn}, {rd}, {ub}) == {filt_name}) = true := by decide +kernel"
    )
    lines.append("")
    part_names = []
    for pi in range(len(h_cuts) - 1):
        a = h_cuts[pi]
        k = h_cuts[pi + 1] - a
        pnm = f"{hint_thm_name}_p{pi}"
        part_names.append((a, k, pnm))
        lines.append(
            f"theorem {pnm} : bnbGoIntTake {rn} {rd} {ub} {k} ({filt_name}.drop {a}) = true := by decide +kernel"
        )
    tail_nm = f"{hint_thm_name}_tail"
    lines.append(
        f"theorem {tail_nm} : bnbGoInt ({filt_name}.drop {h_cuts[-1]}) {rn} {rd} {ub} = true := by decide +kernel"
    )
    lines.append(f"theorem {hint_thm_name} : checkSplitHint {tail_def} ({rn}, {rd}, {ub}) = true := by")
    lines.append(f"  have hbnb : bnbGoInt {filt_name} {rn} {rd} {ub} = true :=")
    for idx_p, (a, k, pnm) in enumerate(part_names):
        if idx_p + 1 == len(part_names):
            lines.append(f"    bnbGoInt_drop_split {rn} {rd} {ub} {a} {k} {filt_name} {pnm} {tail_nm}")
        else:
            lines.append(f"    bnbGoInt_drop_split {rn} {rd} {ub} {a} {k} {filt_name} {pnm} <|")
    lines.append("  unfold checkSplitHint")
    lines.append("  dsimp only")
    lines.append(f"  rw [eq_of_beq {filt_eq_nm}, hbnb]")
    lines.append("  rfl")
    lines.append("")


def write_check_files(cuts, base_span_lists, slice_lists_by_chunk, snaps, total_rows, row2321_data):
    bounds = [0] + cuts + [total_rows]
    reg_end = total_rows - 1
    for ci in range(5):
        base_pts = base_span_lists[ci]
        a, b_end = bounds[ci], bounds[ci + 1]
        tot_slices = sum(len(s) - 1 for s in slice_lists_by_chunk[ci])
        extra_str = " + decomposed row 2321" if ci == 4 else ""
        lines = [
            "module",
            "",
            "public import C94.PricingExec",
            "",
            "/-!",
            f"# C94 G2 Certificate — Kernel Check Chunk {ci}",
            "",
            f"Verifies rows `[{a}, {b_end})` across {len(base_pts) - 1} regular base spans ({tot_slices} slices{extra_str}) using `decide +kernel`.",
            "-/",
            "",
            "@[expose] public section",
            "",
            "namespace C94.Cert",
            "",
            "set_option maxRecDepth 200000",
            "set_option Elab.async false",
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

        m_reg = len(base_pts) - 1
        start_name = "cp0Data" if ci == 0 else f"chkPt{ci}"
        mid_names = [f"cp{ci}_{bi}" for bi in range(1, m_reg)]
        for bi in range(1, m_reg):
            lines.extend(format_chunk_pt(f"cp{ci}_{bi}", snaps[base_pts[bi]]))
            lines.append("")
        if ci == 4:
            mid_names.append("cp4_last")
            lines.extend(format_chunk_pt("cp4_last", snaps[reg_end]))
            lines.append("")
            pt_names_reg = [start_name] + mid_names
        else:
            pt_names_reg = [start_name] + mid_names + [f"chkPt{ci + 1}"]

        lines.append(f"def midPts{ci} : List ChunkPt := [{', '.join(mid_names)}]")
        lines.append("")

        for bi in range(m_reg):
            ba = base_pts[bi]
            s_pts = slice_lists_by_chunk[ci][bi]
            base_nm = pt_names_reg[bi]
            end_nm = pt_names_reg[bi + 1]
            for si in range(len(s_pts) - 1):
                off = s_pts[si] - ba
                cnt = s_pts[si + 1] - s_pts[si]
                lines.append(
                    f"theorem s{ci}_{bi}_{si}_ok : checkG2Slice {base_nm} {off} {cnt} = true := by decide +kernel"
                )
            lines.append(
                f"theorem e{ci}_{bi}_ok : checkG2EndPt {base_nm} {end_nm} = true := by decide +kernel"
            )
            lines.append("")

        if ci == 4:
            tail_u = row2321_data["tailU"]
            hints_u = row2321_data["hintsU"]
            tail_g = row2321_data["tailG"]
            hints_g = row2321_data["hintsG"]

            lines.extend(format_triple_list("r2321TailU", tail_u))
            lines.append("")
            lines.extend(format_triple_list("r2321HintsU", hints_u))
            lines.append("")
            lines.extend(format_triple_list("r2321TailG", tail_g))
            lines.append("")
            lines.extend(format_triple_list("r2321HintsG", hints_g))
            lines.append("")

            lines.append(
                "theorem r2321_base_ok : checkSingleRowSplitBase cp4_last chkPt5 = true := by decide +kernel"
            )
            lines.append("")
            lines.append(
                "theorem r2321_split_data_ok : (rowSplitData cp4_last == some (r2321TailU, r2321HintsU, r2321TailG, r2321HintsG)) = true := by decide +kernel"
            )
            lines.append("")

            for ui, h in enumerate(hints_u):
                _emit_split_hint("r2321TailU", f"r2321FiltU{ui}", f"r2321_filtU{ui}_eq", f"r2321_u_h{ui}", h, tail_u, lines)

            unit_hint_idx = {tuple(h): ui for ui, h in enumerate(hints_u)}
            for gi, h in enumerate(hints_g):
                rn, rd, ub = h
                if tuple(h) in unit_hint_idx:
                    ui = unit_hint_idx[tuple(h)]
                    lines.append(
                        f"theorem r2321_g_h{gi} : checkSplitHint r2321TailG ({rn}, {rd}, {ub}) = true :="
                    )
                    lines.append(
                        f"  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2321_u_h{ui}"
                    )
                    lines.append("")
                else:
                    _emit_split_hint("r2321TailG", f"r2321FiltG{gi}", f"r2321_filtG{gi}_eq", f"r2321_g_h{gi}", h, tail_g, lines)

            u_thms = ", ".join(f"r2321_u_h{ui}" for ui in range(len(hints_u)))
            g_thms = ", ".join(f"r2321_g_h{gi}" for gi in range(len(hints_g)))
            lines.extend([
                "theorem r2321_u_all : r2321HintsU.all (checkSplitHint r2321TailU) = true := by",
                "  unfold r2321HintsU",
                f"  simp only [List.all_cons, List.all_nil, Bool.and_true, {u_thms}]",
                "",
                "theorem r2321_g_all : r2321HintsG.all (checkSplitHint r2321TailG) = true := by",
                "  unfold r2321HintsG",
                f"  simp only [List.all_cons, List.all_nil, Bool.and_true, {g_thms}]",
                "",
                "theorem row2321_ok : checkG2ChunkFast cp4_last chkPt5 = true :=",
                "  checkG2ChunkFast_of_splitParts cp4_last chkPt5 r2321_base_ok",
                "    (eq_of_beq r2321_split_data_ok) r2321_u_all r2321_g_all",
                "",
            ])

        lines.append("end C94.Cert")
        out_p = ROOT / "C94" / f"CertG2Check{ci}.lean"
        txt = "\n".join(lines) + "\n"
        _write_if_changed(out_p, txt)
        print(f"Wrote {out_p}: {len(txt)} bytes ({len(txt)/1024:.1f} KiB), {len(txt.splitlines())} lines, {m_reg} reg spans")


def _emit_slice_tree(base_nm: str, ci: int, bi: int, ba: int, s_pts, lo: int, hi: int) -> str:
    if hi - lo == 1:
        off = s_pts[lo] - ba
        cnt = s_pts[lo + 1] - s_pts[lo]
        return f"(sl {base_nm} {off} {cnt} s{ci}_{bi}_{lo}_ok)"
    mid = (lo + hi) // 2
    left = _emit_slice_tree(base_nm, ci, bi, ba, s_pts, lo, mid)
    right = _emit_slice_tree(base_nm, ci, bi, ba, s_pts, mid, hi)
    return f"(sT {left} {right} (by decide))"


def write_cert_g2(base_span_lists, slice_lists_by_chunk):
    tot_slices = sum(len(s) - 1 for chunk in slice_lists_by_chunk for s in chunk)
    tot_reg_spans = sum(len(chunk) for chunk in slice_lists_by_chunk)
    lines = [
        "module",
        "",
        "public import C94.CertMaster",
        "public import C94.PricingCert",
        "public import C94.CertG2Check0",
        "public import C94.CertG2Check1",
        "public import C94.CertG2Check2",
        "public import C94.CertG2Check3",
        "public import C94.CertG2Check4",
        "",
        "/-!",
        "# C94 G2 Pricing Certificate Assembly (`C94.CertG2`)",
        "",
        f"Chains {tot_reg_spans} sliced regular base spans ({tot_slices} slices) plus decomposed row 2321",
        "across `C94.CertG2Check0`..`C94.CertG2Check4` via `G2SliceSpan_of_slice`, `G2Span_of_slices`,",
        "`G2Span_of_chunkFast`, and `G2Span_trans` across `(0, 1/2)` outside `excludedSet`, then invokes",
        "`c94_master` to prove the exact and rounded upper bounds on `Constant94a.C94` and the additive",
        "bound for `C94.Cert.c94`.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace C94.Cert",
        "",
        "open Constant94a",
        "",
        "def allMidPts : List ChunkPt :=",
        "  midPts0 ++ [chkPt1] ++ midPts1 ++ [chkPt2] ++ midPts2 ++ [chkPt3] ++ midPts3 ++ [chkPt4] ++ midPts4",
        "",
        "/-- The finite set of scenario boundary thresholds excluded by G2 across `(0, 1/2)`. -/",
        "noncomputable def excludedSet : Finset ℝ :=",
        "  (dualsList.map (fun r => (r.yn : ℝ) / r.yd)).toFinset ∪",
        "    (allMidPts.map (fun cp => (cp.prevYn : ℝ) / cp.prevYd)).toFinset",
        "",
        "/-- The verified G2 certificate covers every `t ∈ (0, 1/2) \\ excludedSet` with target",
        "ratio `(Rn : ℝ) / Rd`. -/",
        "theorem hG2_all :",
        "    ∀ t : ℝ, t ∉ excludedSet → 0 < t → t < 1 / 2 →",
        "      ∃ rp : RowParams, RowValid tbl t rp ∧",
        "        ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd := by",
        "  have hinv0 := initSweepState_SweepInv checkAllRowsOK_ok checkEventsOK_ok",
        "  have hidx0 : cp0.evIdx ≤ evList.length := by show 0 ≤ evList.length; exact Nat.zero_le _",
        "  have hyd0 : 0 < cp0.prevYd := by show 0 < 1; exact Nat.one_pos",
        "  have hdone0 : ∀ e ∈ evList.take cp0.evIdx, (e.bpn : ℝ) / e.bpd ≤ (cp0.prevYn : ℝ) / cp0.prevYd := by",
        "    intro e he; simp [cp0] at he",
        "  have hduals_mem : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ excludedSet := fun r hr =>",
        "    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hr))",
        "  have hm_pt : ∀ cp, cp ∈ allMidPts → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun cp hcp =>",
        "    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hcp))",
        "  have hm0 : ∀ {cp}, cp ∈ midPts0 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or])",
        "  have hm1 : ∀ {cp}, cp ∈ midPts1 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])",
        "  have hm2 : ∀ {cp}, cp ∈ midPts2 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])",
        "  have hm3 : ∀ {cp}, cp ∈ midPts3 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])",
        "  have hm4 : ∀ {cp}, cp ∈ midPts4 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, h, or_true])",
        "  have hmc1 : (chkPt1.prevYn : ℝ) / chkPt1.prevYd ∈ excludedSet :=",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])",
        "  have hmc2 : (chkPt2.prevYn : ℝ) / chkPt2.prevYd ∈ excludedSet :=",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])",
        "  have hmc3 : (chkPt3.prevYn : ℝ) / chkPt3.prevYd ∈ excludedSet :=",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])",
        "  have hmc4 : (chkPt4.prevYn : ℝ) / chkPt4.prevYd ∈ excludedSet :=",
        "    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])",
        "  have sl : ∀ basePt off count, checkG2Slice basePt off count = true →",
        "      G2SliceSpan excludedSet basePt off (off + count) := fun basePt off count h =>",
        "    G2SliceSpan_of_slice checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem basePt off count h",
        "  have sT : ∀ {basePt a b c},",
        "      G2SliceSpan excludedSet basePt a b → G2SliceSpan excludedSet basePt b c → 0 < b →",
        "      G2SliceSpan excludedSet basePt a c := fun hab hbc hb =>",
        "    G2SliceSpan_trans hb hduals_mem hab hbc",
        "  have spS : ∀ basePt endPt,",
        "      G2SliceSpan excludedSet basePt 0 (endPt.startIdx - basePt.startIdx) →",
        "      checkG2EndPt basePt endPt = true → G2Span excludedSet basePt endPt := fun basePt endPt hs he =>",
        "    G2Span_of_slices evList_eq_data initSweep_eq_data basePt endPt hs he",
        "  have sp : ∀ a b, checkG2ChunkFast a b = true → G2Span excludedSet a b := fun a b h =>",
        "    G2Span_of_chunkFast checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem a b h",
    ]

    for ci in range(5):
        base_pts = base_span_lists[ci]
        m_reg = len(base_pts) - 1
        start_name = "cp0Data" if ci == 0 else f"chkPt{ci}"
        mid_names = [f"cp{ci}_{bi}" for bi in range(1, m_reg)]
        if ci == 4:
            mid_names.append("cp4_last")
            pt_names_reg = [start_name] + mid_names
            end_name = "chkPt5"
        else:
            end_name = f"chkPt{ci + 1}"
            pt_names_reg = [start_name] + mid_names + [end_name]

        span_vars = []
        for bi in range(m_reg):
            ba = base_pts[bi]
            s_pts = slice_lists_by_chunk[ci][bi]
            k_slices = len(s_pts) - 1
            tree_expr = _emit_slice_tree(pt_names_reg[bi], ci, bi, ba, s_pts, 0, k_slices)
            vnm = f"b{ci}_{bi}"
            span_vars.append(vnm)
            lines.append(
                f"  have {vnm} : G2Span excludedSet {pt_names_reg[bi]} {pt_names_reg[bi + 1]} :="
            )
            lines.append(
                f"    spS {pt_names_reg[bi]} {pt_names_reg[bi + 1]} {tree_expr} e{ci}_{bi}_ok"
            )
        if ci == 4:
            span_vars.append("b4_last")
            lines.append(
                "  have b4_last : G2Span excludedSet cp4_last chkPt5 := sp _ _ row2321_ok"
            )

        if len(span_vars) == 1:
            lines.append(f"  have h{ci} : G2Span excludedSet {start_name} {end_name} := {span_vars[0]}")
        else:
            lines.append(f"  have h{ci} : G2Span excludedSet {start_name} {end_name} :=")
            for si in range(len(span_vars) - 1):
                mem_args = "true_or" if si == 0 else "true_or, or_true"
                lines.append(f"    G2Span_trans (hm{ci} (by simp only [midPts{ci}, List.mem_cons, {mem_args}]))")
                if si + 1 == len(span_vars) - 1:
                    lines.append(f"      {span_vars[si]} {span_vars[si + 1]}")
                else:
                    lines.append(f"      {span_vars[si]} <|")
        if ci == 0:
            lines.append("  rw [cp0Data_eq_cp0 initSweep_eq_data] at h0")

    lines.extend([
        "  have hAll : G2Span excludedSet cp0 chkPt5 :=",
        "    G2Span_trans hmc1 h0 <|",
        "    G2Span_trans hmc2 h1 <|",
        "    G2Span_trans hmc3 h2 <|",
        "    G2Span_trans hmc4 h3 h4",
        "  obtain ⟨_, _, _, _, _, _, hcov⟩ := hAll initSweepState applyChunkPt_cp0 hinv0 hidx0 hyd0 hdone0",
        "  have hcp0_y : (cp0.prevYn : ℝ) / cp0.prevYd = 0 := by",
        "    show ((0 : Nat) : ℝ) / (1 : Nat) = 0; norm_num",
        "  have hcp5_y : (chkPt5.prevYn : ℝ) / chkPt5.prevYd = 1 / 2 := by",
        "    show ((1 : Nat) : ℝ) / (2 : Nat) = 1 / 2; norm_num",
        "  intro t htE ht0 ht12",
        "  exact hcov t (by rw [hcp0_y]; exact ht0) (by rw [hcp5_y]; exact ht12) htE",
        "",
        "private lemma Rn_Rd_eq :",
        "    (Rn : ℝ) / Rd =",
        "      (201431855117992903200674131547545287965417 : ℝ) /",
        "        128261399737095411415305145034022600000000 := by",
        "  unfold Rn Rd; norm_num",
        "",
        "theorem c94_additive_exact :",
        "    c94.AdditiveBound",
        "      ((201431855117992903200674131547545287965417 : ℝ) /",
        "        128261399737095411415305145034022600000000) 7015 := by",
        "  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.1",
        "  rwa [Rn_Rd_eq] at h",
        "",
        "theorem c94_le_exact_proof :",
        "    C94 ≤ (((201431855117992903200674131547545287965417 : ℝ) /",
        "      128261399737095411415305145034022600000000 : ℝ) : EReal) := by",
        "  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.2",
        "  rw [Rn_Rd_eq] at h",
        "  exact le_trans (iInf₂_le c94 c94_feasible) h",
        "",
        "theorem c94_le_1570479158429_proof :",
        "    C94 ≤ (((1570479158429 : ℝ) / 1000000000000 : ℝ) : EReal) := by",
        "  refine le_trans c94_le_exact_proof ?_",
        "  exact EReal.coe_le_coe_iff.mpr (by norm_num)",
        "",
        "end C94.Cert",
    ])
    g2_path = ROOT / "C94" / "CertG2.lean"
    txt = "\n".join(lines) + "\n"
    _write_if_changed(g2_path, txt)
    print(f"Wrote {g2_path}: {len(txt)} bytes ({len(txt)/1024:.1f} KiB), {len(txt.splitlines())} lines")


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
    rows_meta, tiny_f_list, exact_calls, split_hints_list, row_nodes, row_iters, row2321_data, stats = solve_all(
        b, end, reserves, shares, tiny_factors, duals, prop_data, cls_init, events
    )
    cuts = choose_balanced_cutoffs(row_nodes, exact_calls)
    ex_set = {i for i, _ in exact_calls}
    bounds = [0] + cuts + [len(duals)]
    reg_end = len(duals) - 1
    assert bounds[4] < reg_end, (bounds, reg_end)

    base_span_lists = [
        partition_base_spans(bounds[ci], bounds[ci + 1], row_nodes, max_rows=100, max_nodes=15000)
        for ci in range(4)
    ]
    base_span_lists.append(
        partition_base_spans(bounds[4], reg_end, row_nodes, max_rows=80, max_nodes=15000)
    )
    slice_lists_by_chunk = [
        [
            partition_slices(
                pts[bi], pts[bi + 1], row_nodes, row_iters, ex_set,
                max_rows=15, max_ex=10, max_nodes=1500, max_iters=20000
            )
            for bi in range(len(pts) - 1)
        ]
        for pts in base_span_lists
    ]
    all_cuts = sorted(
        set(cuts)
        | {len(duals)}
        | {pt for pts in base_span_lists for pt in pts[1:]}
    )
    chunk_work = [sum(row_nodes[a:b_i]) for a, b_i in zip(bounds[:-1], bounds[1:])]
    chunk_rows = [b_i - a for a, b_i in zip(bounds[:-1], bounds[1:])]
    print(f"Solved in {time.time() - t0:.2f}s: {stats}")
    print(f"cuts={cuts}, chunk_rows={chunk_rows}, chunk_node_work={chunk_work}")
    print(f"total reg base spans = {sum(len(pts) - 1 for pts in base_span_lists)}, total slices = {sum(len(s) - 1 for ch in slice_lists_by_chunk for s in ch)}")
    for ci, pts in enumerate(base_span_lists):
        desc = [
            f"[{pts[k]},{pts[k+1]}):slices={len(slice_lists_by_chunk[ci][k])-1},nd={sum(row_nodes[pts[k]:pts[k+1]])}"
            for k in range(len(pts) - 1)
        ]
        print(f"  Chunk {ci}: " + "; ".join(desc))

    if args.dry_run:
        return

    snaps = trace_checkpoints(cls_init, duals, events, all_cuts, end)
    out_path = ROOT / "C94" / "CertDuals.lean"
    write_cert_duals(out_path, rows_meta, tiny_f_list, exact_calls, split_hints_list,
                     cuts, snaps, events, b_raw, prop_data, cls_init, end)
    txt = out_path.read_text()
    print(f"Wrote {out_path}: {len(txt)} bytes ({len(txt)/1024:.1f} KiB), {len(txt.splitlines())} lines")
    write_check_files(cuts, base_span_lists, slice_lists_by_chunk, snaps, len(duals), row2321_data)
    write_cert_g2(base_span_lists, slice_lists_by_chunk)


if __name__ == "__main__":
    main()
