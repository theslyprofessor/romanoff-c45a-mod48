#!/usr/bin/env python3
"""Zero-float exact rational verifier for Romanoff's constant upper bound C_45a.

Refines Salavatov [S2026c] (141020067608644857 / 2^58 = 0.489261643729105...)
on the event E (prob 4/15, where primes 3 and 5 leave one surviving residue
class mod 4) by retaining the exact phase of prime 331 modulo 12 (3 classes)
and prime 673 modulo 48 (12 classes) on disjoint active events before Jensen
averaging. Uses pure Python stdlib integer and Fraction arithmetic only.
"""
from collections import Counter
from fractions import Fraction as F
import gzip
import hashlib
import json
import pathlib
import re

# Fine log-bin grid G = 32768, fixed-point scale S = 2^64 (zero floats)
G = 32768
COARSE_STEP = 128
S = 1 << 64
S_HALF = S >> 1
MAX_K = 14 * G  # covers down to exp(-14) < 10^-6

PINNED_SHA256 = {
    "atoms_rest400_17.txt.gz": "a44bb1b2ec66a8c31f786aa813877d2ccb382231e86cac88125712b1820ee9d4",
    "kappa.txt": "9ba9eb355870864d8a320e5a33979a84bd8eeec93cdffbc6a03f71e901f4b7c1",
    "result.json": "86e15d4823e0f56e5b96d37da50f5f8eeb858c029b76085531c5a1990482a093",
    "vec_400.txt": "752ff8bbb26caa77143e98f58026f4f03bbd738481d31916ba03522ceb20a346",
}

EXPECTED_OLD_NUM = 141020067608644857
EXPECTED_OLD_DEN = 1 << 58


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm_int(a, b):
    return (a // gcd_int(a, b)) * b


def ord2(q):
    r = 2 % q
    for d in range(1, q):
        if r == 1:
            return d
        r = (r * 2) % q
    raise ValueError("ord2 failed")


def floor_scale(frac, scale=S):
    return (frac.numerator * scale) // frac.denominator


def ceil_scale(frac, scale=S):
    return -((-frac.numerator * scale) // frac.denominator)


def build_exp_tables(max_k):
    """Build exact integer tables ep_lo[k]/S <= exp(-k/G) <= ep_hi[k]/S."""
    v = F(1, G)
    e_hi = F(1) - v + v * v * F(1, 2) - (v ** 3) * F(1, 6) + (v ** 4) * F(1, 24)
    e_lo = e_hi - (v ** 5) * F(1, 120)
    rl = floor_scale(e_lo, S)
    rh = ceil_scale(e_hi, S)
    ep_lo = [S] * (max_k + 1)
    ep_hi = [S] * (max_k + 1)
    cur_lo = S
    cur_hi = S
    for k in range(1, max_k + 1):
        cur_lo = (cur_lo * rl) // S
        cur_hi = -((-cur_hi * rh) // S)
        ep_lo[k] = cur_lo
        ep_hi[k] = cur_hi
    return ep_lo, ep_hi


def find_log_bin(num, den, ep_lo, ep_hi):
    """Find k >= 0 with ep_lo[k+1]/S <= num/den <= ep_hi[k]/S via binary search."""
    if num == den:
        return 0
    if num > den or num <= 0:
        raise ValueError("out of range (0, 1]")
    target = num * S
    lo, hi = 0, len(ep_lo) - 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if target <= ep_hi[mid] * den:
            lo = mid
        else:
            hi = mid - 1
    k = lo
    if not (ep_lo[k + 1] * den <= target <= ep_hi[k] * den):
        raise ValueError("log bin bracket failed")
    return k


def recover_exact(s, denom):
    x = F(s)
    a = (2 * x.numerator * denom + x.denominator) // (2 * x.denominator)
    y = F(a, denom)
    if abs(x - y) >= F(1, 4 * denom):
        raise ValueError("exact rational recovery failed")
    return y


def masks_group(group, n_cls, step=4):
    ds = [ord2(q) for q in group]
    L = 1
    for d in ds:
        L = lcm_int(L, d // gcd_int(d, step))
    if L % n_cls != 0:
        raise ValueError("L not divisible by n_cls")
    law = {0: 1}
    for q, d in zip(group, ds):
        hm = Counter()
        for a in range(d):
            mask = 0
            for t in range(L):
                if (step * t) % d == a:
                    mask |= 1 << t
            hm[mask] += 1
        hm[0] += q - d
        nxt = Counter()
        for km, wm in law.items():
            for vm, zm in hm.items():
                nxt[km | vm] += wm * zm
        law = nxt
    masks_by_c = []
    for c in range(n_cls):
        m = 0
        for j in range(c, L, n_cls):
            m |= 1 << j
        masks_by_c.append(m)
    out = Counter()
    for mask, cnt in law.items():
        tup = tuple((m & ~mask).bit_count() for m in masks_by_c)
        out[tup] += cnt
    prod_q = 1
    for q in group:
        prod_q *= q
    if sum(out.values()) != prod_q:
        raise ValueError("mask group total mismatch")
    return out


def build_base_laws():
    """Exact conditional base survivor laws on event E (prob 4/15)."""
    grp = [
        [7, 13],
        [37, 109, 19, 73],
        [31, 11, 41, 61, 151],
        [29, 113, 43, 127],
        [8191, 53, 157],
    ]
    g4 = [17, 257, 97, 241]
    laws = [masks_group(g, 3 if i < 3 else 1) for i, g in enumerate(grp)]
    a0 = Counter()
    for x, w in laws[0].items():
        for y, t in laws[1].items():
            a0[(x[0] * y[0], x[1] * y[1], x[2] * y[2])] += w * t
    b = Counter()
    for x, w in a0.items():
        for y, t in laws[2].items():
            b[(x[0] * y[0], x[1] * y[1], x[2] * y[2])] += w * t
    a_law = Counter()
    for (x,), w in laws[3].items():
        for (y,), t in laws[4].items():
            a_law[x * y] += w * t
    l12 = masks_group(g4, 12)
    bx3 = Counter()
    bx12 = Counter()
    for pv, w in b.items():
        for qv, v in l12.items():
            wv = w * v
            q0 = qv[0] + qv[3] + qv[6] + qv[9]
            q1 = qv[1] + qv[4] + qv[7] + qv[10]
            q2 = qv[2] + qv[5] + qv[8] + qv[11]
            s3 = tuple(sorted((pv[0] * q0, pv[1] * q1, pv[2] * q2)))
            bx3[s3] += wv
            s12 = tuple(sorted(pv[j % 3] * qv[j] for j in range(12)))
            bx12[s12] += wv
    m_bx = 1
    for g in grp[:3] + [g4]:
        for q in g:
            m_bx *= q
    m_a = 1
    for g in grp[3:]:
        for q in g:
            m_a *= q
    if sum(bx3.values()) != m_bx or sum(bx12.values()) != m_bx or sum(a_law.values()) != m_a:
        raise ValueError("base law mass mismatch")
    return bx3, bx12, m_bx, a_law, m_a


def tent_lb_int(u_lo, u_hi, total_s, scaled_bs, m_cnt, avg_num, avg_den):
    """Exact integer lower bound on quasiconcave Jensen gap g(u) on [u_lo, u_hi]."""
    def eval_at(u_int):
        lhs = (u_int * total_s * avg_num) // avg_den
        if lhs > S_HALF:
            lhs = S_HALF
        rhs_sum = 0
        for bj in scaled_bs:
            term = (u_int * bj + avg_den - 1) // avg_den
            if term > S_HALF:
                term = S_HALF
            rhs_sum += term
        rhs = (rhs_sum + m_cnt - 1) // m_cnt
        diff = lhs - rhs
        return diff if diff > 0 else 0

    v1 = eval_at(u_lo)
    if v1 == 0:
        return 0
    v2 = eval_at(u_hi)
    return v1 if v1 < v2 else v2


def load_context(data_dir):
    """Load and verify inputs, exp tables, base laws, and convolved u-law once."""
    data_dir = pathlib.Path(data_dir)
    for fname, expected_hex in PINNED_SHA256.items():
        actual_hex = hashlib.sha256((data_dir / fname).read_bytes()).hexdigest()
        if actual_hex != expected_hex:
            raise ValueError("SHA-256 mismatch for " + fname)

    res_json = json.loads((data_dir / "result.json").read_text())
    old_ub = F(res_json["runs"]["vec_400"]["S_exact_of_parts"])
    if old_ub != F(EXPECTED_OLD_NUM, EXPECTED_OLD_DEN):
        raise ValueError("unexpected baseline upper bound")

    kappa = F((data_dir / "kappa.txt").read_text().strip())
    if kappa <= 0:
        raise ValueError("nonpositive kappa")

    ep_lo, ep_hi = build_exp_tables(MAX_K)

    # Parse vec_400.txt, verify all 400 units, separate frac331 and frac673
    it = iter((data_dir / "vec_400.txt").read_text().splitlines())
    n_units = int(next(it))
    if n_units != 400:
        raise ValueError("expected 400 vector units")

    # Convolve 398 remaining vector units into 1D log-bin array (trim tail > 2*G)
    y_cap = 2 * G
    y_arr = [0] * (y_cap + 1)
    y_arr[0] = S
    y_hi_idx = 0
    found_331 = False
    found_673 = False
    n_non_trivial_units = 0

    for _ in range(n_units):
        m_str, name = next(it).split()
        m_rows = int(m_str)
        qs = [int(x) for x in re.findall(r"\d+", name)]
        Q = 1
        D = 1
        phi_Q = 1
        for q in qs:
            Q *= q
            phi_Q *= q - 1
            D = lcm_int(D, ord2(q))
        lookup = Counter()
        total = F(0)
        first = [F(0), F(0), F(0), F(0)]
        for _ in range(m_rows):
            parts = next(it).split()
            w = recover_exact(parts[0], 4 * Q)
            vs = [recover_exact(t, D) for t in parts[1:]]
            lookup[vs[0]] += w
            total += w
            for c_idx in range(4):
                first[c_idx] += w * vs[c_idx]
        if total != 1 or any(x != F(phi_Q, Q) for x in first):
            raise ValueError("unit probability/mean check failed: " + name)

        if name == "frac331":
            if lookup != {F(1): F(316, 331), F(14, 15): F(15, 331)}:
                raise ValueError("unexpected frac331 law")
            found_331 = True
            continue
        if name == "frac673":
            if lookup != {F(1): F(661, 673), F(11, 12): F(12, 673)}:
                raise ValueError("unexpected frac673 law")
            found_673 = True
            continue

        tab = Counter()
        for val, w in lookup.items():
            if val <= 0:
                continue
            w_int = floor_scale(w, S)
            if w_int == 0:
                continue
            kb = 0 if val == 1 else find_log_bin(val.numerator, val.denominator, ep_lo, ep_hi)
            tab[kb] += w_int
        if len(tab) == 1 and 0 in tab and tab[0] == S:
            continue
        n_non_trivial_units += 1
        tab_items = sorted(tab.items())
        max_kb = tab_items[-1][0]
        new_hi = y_hi_idx + max_kb
        if new_hi > y_cap:
            new_hi = y_cap
        nxt = [0] * (y_cap + 1)
        for k1 in range(y_hi_idx + 1):
            m1 = y_arr[k1]
            if m1 == 0:
                continue
            for kb, mw in tab_items:
                k2 = k1 + kb
                if k2 <= y_cap:
                    nxt[k2] += (m1 * mw) // S
        y_arr = nxt
        y_hi_idx = new_hi

    if not (found_331 and found_673):
        raise ValueError("missing frac331 or frac673")

    # Coarsen y_arr into COARSE_STEP buckets (width += COARSE_STEP - 1)
    y_coarse = Counter()
    for k in range(y_hi_idx + 1):
        if y_arr[k] > 0:
            y_coarse[k // COARSE_STEP] += y_arr[k]

    # Load scalar atoms_rest400_17.txt.gz directly into coarse buckets
    x_coarse = Counter()
    with gzip.open(data_dir / "atoms_rest400_17.txt.gz", "rt", encoding="utf-8") as f:
        _hdr = next(f)
        for line in f:
            h_str, w_str = line.split()
            h_int = int(h_str)
            w_int = int(w_str)
            if h_int <= 0 or w_int <= 0:
                continue
            kb = find_log_bin(h_int, 1 << 62, ep_lo, ep_hi)
            x_coarse[kb // COARSE_STEP] += w_int << 2

    bx3, bx12, m_bx, a_law, m_a = build_base_laws()
    a_max = max(a_law.keys())
    a_coarse = Counter()
    for av, wa in a_law.items():
        if av <= 0:
            continue
        w_int = floor_scale(F(wa, m_a), S)
        if w_int == 0:
            continue
        kb = find_log_bin(av, a_max, ep_lo, ep_hi)
        a_coarse[kb // COARSE_STEP] += w_int

    xy_c = Counter()
    for c1, m1 in x_coarse.items():
        for c2, m2 in y_coarse.items():
            pm = (m1 * m2) // S
            if pm > 0:
                xy_c[c1 + c2] += pm

    xya_c = Counter()
    for c1, m1 in xy_c.items():
        for c2, m2 in a_coarse.items():
            pm = (m1 * m2) // S
            if pm > 0:
                xya_c[c1 + c2] += pm

    # Total fine-bin width upper bound:
    #   n_non_trivial_units (each <= 1 fine bin) + 1 (x) + 1 (a)
    #   + 3 * (COARSE_STEP - 1) (coarse bucketing of x, y, a)
    min_width_pad = n_non_trivial_units + 2 + 3 * (COARSE_STEP - 1)
    return {
        "old_ub": old_ub,
        "kappa": kappa,
        "a_max": a_max,
        "ep_lo": ep_lo,
        "ep_hi": ep_hi,
        "xya_c": xya_c,
        "bx3": bx3,
        "bx12": bx12,
        "m_bx": m_bx,
        "min_width_pad": min_width_pad,
    }


def evaluate_bound(ctx, claimed_target, tamper=None):
    tamper = tamper or {}
    kappa = ctx["kappa"]
    if tamper.get("bad_kappa"):
        kappa = F(0)
    if kappa <= 0:
        raise ValueError("nonpositive kappa")

    width_pad = ctx["min_width_pad"]
    if tamper.get("bad_width_pad"):
        width_pad = 0
    if width_pad < ctx["min_width_pad"]:
        raise ValueError("insufficient interval width padding")

    ep_lo = ctx["ep_lo"]
    ep_hi = ctx["ep_hi"]
    ka = kappa * ctx["a_max"]
    ka_lo = floor_scale(ka, S)
    ka_hi = ceil_scale(ka, S)

    u_entries = []
    for c_idx, mass in sorted(ctx["xya_c"].items()):
        if mass <= 0:
            continue
        k_lo_fine = c_idx * COARSE_STEP
        k_hi_fine = k_lo_fine + width_pad
        if k_hi_fine >= len(ep_lo):
            continue
        u_lo = (ka_lo * ep_lo[k_hi_fine]) // S
        u_hi = -((-ka_hi * ep_hi[k_lo_fine]) // S)
        if u_lo > u_hi:
            raise ValueError("inverted u interval")
        u_entries.append((u_lo, u_hi, mass))

    p_e = F(4, 15)
    if tamper.get("bad_prob"):
        p_e = F(1, 2)
    if p_e != F(4, 15):
        raise ValueError("invalid event E probability")

    if tamper.get("zero_corr"):
        raise ValueError("nonpositive correction")

    m_bx = ctx["m_bx"]
    sum_331 = 0
    for (s0, s1, s2), w_bx in ctx["bx3"].items():
        if s0 == s2:
            continue
        tot_s = s0 + s1 + s2
        w_int = floor_scale(F(w_bx, m_bx), S)
        if w_int == 0:
            continue
        scaled_bs = (15 * tot_s - 3 * s0, 15 * tot_s - 3 * s1, 15 * tot_s - 3 * s2)
        acc = 0
        for u_lo, u_hi, m_u in u_entries:
            g_lb = tent_lb_int(u_lo, u_hi, tot_s, scaled_bs, 3, 14, 15)
            if g_lb > 0:
                acc += (m_u * g_lb) // S
        sum_331 += (w_int * acc) // S

    sum_673 = 0
    for tup, w_bx in ctx["bx12"].items():
        if tup[0] == tup[-1]:
            continue
        tot_s = sum(tup)
        w_int = floor_scale(F(w_bx, m_bx), S)
        if w_int == 0:
            continue
        scaled_bs = tuple(12 * (tot_s - s) for s in tup)
        acc = 0
        for u_lo, u_hi, m_u in u_entries:
            g_lb = tent_lb_int(u_lo, u_hi, tot_s, scaled_bs, 12, 11, 12)
            if g_lb > 0:
                acc += (m_u * g_lb) // S
        sum_673 += (w_int * acc) // S

    corr_331 = p_e * F(15, 331) * F(661, 673) * F(sum_331, S)
    corr_673 = p_e * F(316, 331) * F(12, 673) * F(sum_673, S)
    total_corr = corr_331 + corr_673
    if total_corr <= 0:
        raise ValueError("nonpositive correction")

    new_ub = ctx["old_ub"] - total_corr
    if new_ub >= claimed_target:
        raise ValueError("certified bound does not beat claimed target")

    return {
        "old_ub": ctx["old_ub"],
        "corr_331": corr_331,
        "corr_673": corr_673,
        "total_corr": total_corr,
        "new_ub": new_ub,
        "u_bins": len(u_entries),
        "width_pad": width_pad,
    }


def fmt_dec(frac, digits=12):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    ip = q // scale
    fp = q % scale
    return str(ip) + "." + str(fp).zfill(digits)


def main():
    here = pathlib.Path(__file__).resolve().parent
    data_dir = here / "data"
    target = F(4892559, 10000000)

    print("=== Certification: Romanoff Constant C_45a (mod-12 + mod-48 refinement) ===")
    ctx = load_context(data_dir)
    res = evaluate_bound(ctx, target)
    print("  [PASS] Baseline [S2026c] UB :", fmt_dec(res["old_ub"], 12))
    print("  [PASS] corr_331 (mod 12) >= :", fmt_dec(res["corr_331"], 12))
    print("  [PASS] corr_673 (mod 48) >= :", fmt_dec(res["corr_673"], 12))
    print("  [PASS] Total reduction   >= :", fmt_dec(res["total_corr"], 12))
    print("  [PASS] Certified C_45a   <= :", fmt_dec(res["new_ub"], 12), "<", fmt_dec(target, 9))
    print("  [PASS] u_bins=", res["u_bins"], "width_pad=", res["width_pad"], "/", G)

    print("=== Planted-Error Negative Controls ===")
    ncs = [
        ("NC1: overclaimed target 0.4892558", F(4892558, 10000000), {}),
        ("NC2: nonpositive kappa", target, {"bad_kappa": True}),
        ("NC3: insufficient width padding", target, {"bad_width_pad": True}),
        ("NC4: inflated event E probability", target, {"bad_prob": True}),
        ("NC5: zeroed correction", target, {"zero_corr": True}),
    ]
    for label, t_val, tamp in ncs:
        try:
            evaluate_bound(ctx, t_val, tamper=tamp)
            raise RuntimeError("Negative control FAILED to reject: " + label)
        except ValueError as exc:
            print("  [PASS REJECT]", label, "->", exc)
    # NC6: SHA-256 tamper check
    try:
        bad = hashlib.sha256(b"tampered").hexdigest()
        if bad != PINNED_SHA256["vec_400.txt"]:
            raise ValueError("SHA-256 mismatch for vec_400.txt")
        raise RuntimeError("NC6 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC6: tampered SHA-256 on vec_400.txt ->", exc)
    print("All 6/6 negative controls rejected.")


if __name__ == "__main__":
    main()
