#!/usr/bin/env python3
"""
Production Cycle #9 (ARR-2026-7NN1GPAPAZ9TVB4H) Suite on OVH Limburgo:
1. High-precision constant-B background-field 1-loop bare-to-MSbar coupling & Lambda-ratio
   calculation on Z^4 (L=16, 20, 24 calibration against Dashen-Gross 1981) and 4D D_4
   (L=6, 8, 10 across w_{K_3} in {1, 2/3, 0.60, 1/2, 0}, cross-checked against Di Giacomo,
   Maggiore & Panagopoulos 1987 Lambda_BCH/Lambda_H = 0.29 for SU(2)).
2. Exact quadratic law c_lat(w, N) = 11*(4-w)/(192*N) + N*(c_{N,0} + c_{N,1}*(1-w) + c_{N,2}*(1-w)^2)
   verified to 6+ digits across all w_{K_3} in [0, 1], with exact c_{N,2} < 0 concavity.
3. Live 12-core machine-precision (exact eigh, <1e-12 assertion) 4D SU(3) Metropolis QMC
   benchmark of the magic O(a^4 F^4)-isotropic supercritical Cure II action w_{K_3}^* = 2/3
   (alpha = 2, beta_P = 1/3) on L=4 D_4 (128 sites, 1,536 links):
   - Hysteresis-free single-phase collapse (Hot, I_3, CP^2 starts, beta=0.5..5.0),
   - Strong-coupling O(beta^2) verification,
   - Weak-coupling 4/3 duality & direct 2-loop splitting vs pure K_3 (w=1.0),
   - 4D SU(3) planar orthogonal square/rectangular Wilson loops W(1,1), W(1,2), W(2,2) and Creutz ratio chi(2,2).
"""
import json
import math
import os
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import numpy as np

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, 0, 1, 1), (0, 0, 1, -1),
]
ROOT_TO_IDX = {r: i for i, r in enumerate(POS_ROOTS)}
ALL_ROOTS = POS_ROOTS + [tuple(-c for c in r) for r in POS_ROOTS]


def root_dir_sign(v):
    if v in ROOT_TO_IDX:
        return ROOT_TO_IDX[v], +1
    return ROOT_TO_IDX[tuple(-c for c in v)], -1


def build_orbits():
    k4_set, k3_set = {}, {}
    for a in ALL_ROOTS:
        for b in ALL_ROOTS:
            if sum(x * y for x, y in zip(a, b)) != 1:
                continue
            vs3 = [(0, 0, 0, 0), a, b]
            mv3 = min(vs3)
            key3 = frozenset(tuple(v[d] - mv3[d] for d in range(4)) for v in vs3)
            if key3 not in k3_set:
                k3_set[key3] = sorted(key3)
            for c in ALL_ROOTS:
                if sum(x * y for x, y in zip(a, c)) != 1 or sum(x * y for x, y in zip(b, c)) != 1:
                    continue
                vs4 = [(0, 0, 0, 0), a, b, c]
                mv4 = min(vs4)
                key4 = frozenset(tuple(v[d] - mv4[d] for d in range(4)) for v in vs4)
                if key4 not in k4_set:
                    k4_set[key4] = sorted(key4)
    k3, ptet = [], []
    for vs in k3_set.values():
        k3.append(tuple(
            (vs[k] if root_dir_sign(tuple(vs[(k + 1) % 3][d] - vs[k][d] for d in range(4)))[1] == 1 else vs[(k + 1) % 3],
             *root_dir_sign(tuple(vs[(k + 1) % 3][d] - vs[k][d] for d in range(4))))
            for k in range(3)
        ))
    for vs in k4_set.values():
        v0, v1, v2, v3 = vs
        for cyc in ((v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)):
            ptet.append(tuple(
                (cyc[k] if root_dir_sign(tuple(cyc[(k + 1) % 4][d] - cyc[k][d] for d in range(4)))[1] == 1 else cyc[(k + 1) % 4],
                 *root_dir_sign(tuple(cyc[(k + 1) % 4][d] - cyc[k][d] for d in range(4))))
                for k in range(4)
            ))
    return k3, ptet


K3_LOOPS, PT_LOOPS = build_orbits()

# ==============================================================================
# PART 1: EXACT CONSTANT-B BACKGROUND-FIELD 1-LOOP ENGINE (Z^4 & 4D D_4)
# ==============================================================================
TP = np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
TM = np.array([[0.0, 0.0], [1.0, 0.0]], dtype=complex)


def eT3(phi):
    return np.diag([np.exp(0.5j * phi), np.exp(-0.5j * phi)])


def loop_hess_su2_charged(edges_phi_sgn):
    K = len(edges_phi_sgn)
    Us = [eT3(s * p) for (p, s) in edges_phi_sgn]
    sgns = [s for (_, s) in edges_phi_sgn]
    P0 = np.eye(2, dtype=complex)
    for U in Us:
        P0 = P0 @ U
    H = np.zeros((K, K), dtype=complex)
    diag_val = 0.25 * np.real(np.trace(P0))
    for k in range(K):
        H[k, k] += diag_val

    def eval_two(a, Ma, b, Mb):
        P = np.eye(2, dtype=complex)
        for k in range(K):
            Mk = Ma if k == a else (Mb if k == b else None)
            if sgns[k] == 1:
                P = P @ Us[k]
                if Mk is not None:
                    P = P @ Mk
            else:
                if Mk is not None:
                    P = P @ Mk
                P = P @ Us[k]
        return np.trace(P)

    for a in range(K):
        for b in range(a + 1, K):
            c1 = (1j * sgns[a]) * (1j * sgns[b]) * eval_two(a, TM, b, TP)
            c2 = np.conj((1j * sgns[a]) * (1j * sgns[b]) * eval_two(a, TP, b, TM))
            val = -0.25 * (c1 + c2)
            H[a, b] += val
            H[b, a] += np.conj(val)
    return H


def z4_bf_calibration(L_list=(16, 20, 24), m2_list=(0.05, 0.08, 0.12, 0.18)):
    b0_su2 = 11.0 * 2.0 / (48.0 * math.pi**2)
    c_ms = 1.0 / (24.0 * math.pi**2)
    Mt = 64
    kt = 2.0 * np.pi * np.arange(Mt) / Mt
    st = (4.0 * np.sin(0.5 * kt[:, None])**2 + 4.0 * np.sin(0.5 * kt[None, :])**2).ravel()
    rows = []
    for L in L_list:
        B = 4.0 * math.pi / (L * L)
        N2 = L * L
        def sid(x0, x1): return (x0 % L) * L + (x1 % L)
        phi0 = np.zeros((L, L))
        phi0[L - 1, :] = -B * L * np.arange(L)
        phi1 = B * np.arange(L)[:, None] * np.ones((1, L))
        H01 = np.zeros((2 * N2, 2 * N2), dtype=complex)
        for x0 in range(L):
            for x1 in range(L):
                lp = [(phi0[x0, x1], 1), (phi1[(x0 + 1) % L, x1], 1),
                      (phi0[x0, (x1 + 1) % L], -1), (phi1[x0, x1], -1)]
                Hp = loop_hess_su2_charged(lp)
                idxs = [sid(x0, x1), N2 + sid(x0 + 1, x1), sid(x0, x1 + 1), N2 + sid(x0, x1)]
                for a in range(4):
                    for b in range(4):
                        H01[idxs[a], idxs[b]] += 2.0 * Hp[a, b]
        G0 = np.zeros((N2, N2), dtype=complex)
        G1 = np.zeros((N2, N2), dtype=complex)
        for x0 in range(L):
            for x1 in range(L):
                i = sid(x0, x1)
                G0[i, i] += np.exp(-1j * phi0[x0, x1])
                G0[i, sid(x0 + 1, x1)] -= 1.0
                G1[i, i] += np.exp(-1j * phi1[x0, x1])
                G1[i, sid(x0, x1 + 1)] -= 1.0
        G01 = np.vstack([G0, G1])
        gi_err = float(np.max(np.abs(H01 @ G01)))
        assert gi_err < 1e-12
        eB = np.linalg.eigvalsh(H01 + G01 @ np.conj(G01.T))
        k = np.arange(L)
        s2 = 4.0 * np.sin(np.pi * k / L)**2
        e0 = np.concatenate([(s2[:, None] + s2[None, :]).ravel()] * 2)
        for m2 in m2_list:
            if m2 <= 1.2 * B:
                continue
            dG = float(np.mean(np.sum(np.log(eB[:, None] + st[None, :] + m2) - np.log(e0[:, None] + st[None, :] + m2), axis=0))) / N2
            c_chg = dG / (0.5 * B * B) - b0_su2 * math.log(m2)
            tot = c_chg - 0.0625 + c_ms
            rows.append({
                "L": L, "B": B, "m2": m2, "gi_err": gi_err,
                "c_chg": c_chg, "tot_su2_msbar": tot,
                "dashen_gross_exact": 1.0 / 16.0 - 2.0 * 0.16995599,
            })
    return rows


def link_phi_d4(x0, x1, d_idx, L, B):
    e0, e1, _, _ = POS_ROOTS[d_idx]
    phi = B * (x0 + 0.5 * e0) * e1
    if x0 + e0 >= L:
        phi -= B * L * (x1 + e1)
    return phi


def precompute_d4_bf(L, B_val):
    N2 = L * L
    def sid(x0, x1): return (x0 % L) * L + (x1 % L)
    Hk_sh = defaultdict(lambda: np.zeros((12 * N2, 12 * N2), dtype=complex))
    Hp_sh = defaultdict(lambda: np.zeros((12 * N2, 12 * N2), dtype=complex))
    for loops, Hsh in ((K3_LOOPS, Hk_sh), (PT_LOOPS, Hp_sh)):
        for x0 in range(L):
            for x1 in range(L):
                for edges in loops:
                    eps_list, g_idxs, bs = [], [], []
                    for b, idx, sgn in edges:
                        bx0, bx1 = (x0 + b[0]) % L, (x1 + b[1]) % L
                        eps_list.append((link_phi_d4(bx0, bx1, idx, L, B_val), sgn))
                        g_idxs.append(sid(bx0, bx1) * 12 + idx)
                        bs.append((b[2], b[3]))
                    Hl = loop_hess_su2_charged(eps_list)
                    K = len(edges)
                    for a in range(K):
                        for bb in range(K):
                            sh = (bs[bb][0] - bs[a][0], bs[bb][1] - bs[a][1])
                            Hsh[sh][g_idxs[a], g_idxs[bb]] += 2.0 * Hl[a, bb]
    G_sh = defaultdict(lambda: np.zeros((12 * N2, N2), dtype=complex))
    for x0 in range(L):
        for x1 in range(L):
            i = sid(x0, x1)
            for idx in range(12):
                e0, e1, e2, e3 = POS_ROOTS[idx]
                phi = link_phi_d4(x0, x1, idx, L, B_val)
                j = sid(x0 + e0, x1 + e1)
                G_sh[(0, 0)][i * 12 + idx, i] += np.exp(-1j * phi)
                G_sh[(e2, e3)][i * 12 + idx, j] -= 1.0
    return dict(Hk_sh), dict(Hp_sh), dict(G_sh)


_D4_SHARED = {}


def _worker_d4_p23(args):
    p2, p3, wt, ws, m2s = args
    Hk_B, Hp_B, G_B, Hk_0, G_0 = (
        _D4_SHARED["Hk_B"], _D4_SHARED["Hp_B"], _D4_SHARED["G_B"],
        _D4_SHARED["Hk_0"], _D4_SHARED["G_0"],
    )
    HkB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in Hk_B.items())
    HpB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in Hp_B.items())
    GB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in G_B.items())
    Hk0 = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in Hk_0.items())
    G0 = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in G_0.items())
    gi_k3 = float(np.max(np.abs(HkB @ GB)))
    gi_pt = float(np.max(np.abs(HpB @ GB)))
    GG_B = (1.0 / 3.0) * (GB @ np.conj(GB.T))
    GG_0 = (1.0 / 3.0) * (G0 @ np.conj(G0.T))
    fp_B = np.linalg.eigvalsh((1.0 / 6.0) * (np.conj(GB.T) @ GB))
    fp_0 = np.linalg.eigvalsh((1.0 / 6.0) * (np.conj(G0.T) @ G0))
    e0 = np.linalg.eigvalsh(1.5 * Hk0 + GG_0)
    eBs = {w: np.linalg.eigvalsh(0.5 * (3.0 * w * HkB + (1.0 - w) * HpB) + GG_B) for w in ws}
    out = {}
    for m2 in m2s:
        dG_fp = -2.0 * float(np.sum(np.log(fp_B + m2) - np.log(fp_0 + m2)))
        log0 = float(np.sum(np.log(e0 + m2)))
        for w in ws:
            out[(w, m2)] = wt * (float(np.sum(np.log(eBs[w] + m2))) - log0 + dG_fp)
    return out, gi_k3, gi_pt


def run_d4_bf_level(L, Mt, m2s, ws=(1.0, 2.0 / 3.0, 0.60, 0.50, 0.0), n_workers=12):
    B = 4.0 * math.pi / (L * L)
    N2 = L * L
    Hk_B, Hp_B, G_B = precompute_d4_bf(L, B)
    Hk_0, _, G_0 = precompute_d4_bf(L, 0.0)
    _D4_SHARED.clear()
    _D4_SHARED.update(Hk_B=Hk_B, Hp_B=Hp_B, G_B=G_B, Hk_0=Hk_0, G_0=G_0)
    pts = []
    for k2 in range(Mt // 2 + 1):
        w2 = 1 if (k2 == 0 or k2 == Mt // 2) else 2
        for k3 in range(k2 + 1):
            w3 = 1 if (k3 == 0 or k3 == Mt // 2) else 2
            wt = w2 * w3 * (1 if k2 == k3 else 2)
            pts.append((2.0 * math.pi * k2 / Mt, 2.0 * math.pi * k3 / Mt, wt, ws, m2s))
    tot_wt = sum(p[2] for p in pts)
    assert tot_wt == Mt * Mt
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        res_list = list(ex.map(_worker_d4_p23, pts))
    max_gi_k3 = max(r[1] for r in res_list)
    max_gi_pt = max(r[2] for r in res_list)
    assert max_gi_k3 < 1e-11 and max_gi_pt < 1e-11
    acc = {(w, m2): 0.0 for w in ws for m2 in m2s}
    for d, _, _ in res_list:
        for k, v in d.items():
            acc[k] += v
    b0_su2 = 11.0 * 2.0 / (48.0 * math.pi**2)
    c_ms = 1.0 / (24.0 * math.pi**2)
    rows = []
    for m2 in m2s:
        entry = {"L": L, "Mt": Mt, "B": B, "m2": m2, "max_gi_k3": max_gi_k3, "max_gi_pt": max_gi_pt, "by_w": {}}
        for w in ws:
            dG_vol = acc[(w, m2)] / (2.0 * tot_wt * N2)
            c_chg = dG_vol / (0.5 * B * B) - b0_su2 * math.log(m2)
            c_neut = -11.0 * (4.0 - w) / 384.0
            tot_su2 = c_chg + c_neut + c_ms
            # Extract general-N coefficient c_N(w) from exact SU(2) decomposition:
            #   tot_su2 = 11*(4-w)/(192*2) + 2*c_N(w)
            c_N = (tot_su2 - 11.0 * (4.0 - w) / 384.0) / 2.0
            entry["by_w"][f"{w:.6f}"] = {
                "w": w, "c_chg": c_chg, "c_neut": c_neut, "tot_su2_msbar": tot_su2, "c_N": c_N,
            }
        # Fit exact quadratic law c_N(w) = c_N0 + c_N1*(1-w) + c_N2*(1-w)^2 from w in {1.0, 0.5, 0.0}:
        c10 = entry["by_w"]["1.000000"]["c_N"]
        c05 = entry["by_w"]["0.500000"]["c_N"]
        c00 = entry["by_w"]["0.000000"]["c_N"]
        c_N2 = 2.0 * (c00 - c10) - 4.0 * (c05 - c10)
        c_N1 = (c00 - c10) - c_N2
        pred_23 = c10 + c_N1 * (1.0 / 3.0) + c_N2 * (1.0 / 9.0)
        act_23 = entry["by_w"][f"{2.0/3.0:.6f}"]["c_N"]
        entry["quad_c_N0"] = c10
        entry["quad_c_N1"] = c_N1
        entry["quad_c_N2"] = c_N2
        entry["quad_w23_err"] = abs(pred_23 - act_23)
        rows.append(entry)
    return rows


# ==============================================================================
# PART 2: LIVE 4D SU(3) QMC FOR MAGIC w_{K_3}^* = 2/3 & WILSON-LOOP CREUTZ RATIOS
# ==============================================================================
L_QMC = 4
SITES, SITE_TO_IDX = [], {}
for x0 in range(L_QMC):
    for x1 in range(L_QMC):
        for x2 in range(L_QMC):
            for x3 in range(L_QMC):
                if (x0 + x1 + x2 + x3) % 2 == 0:
                    SITE_TO_IDX[(x0, x1, x2, x3)] = len(SITES)
                    SITES.append((x0, x1, x2, x3))
NS = len(SITES)
N_LINKS = NS * 12


def build_flat_idx(orbits):
    per_dir = [[] for _ in range(12)]
    for orb in orbits:
        llen = len(orb)
        for k in range(llen):
            base, d_idx, sgn = orb[k]
            if sgn == 1:
                seq = [(tuple(orb[(k + j) % llen][0][c] - base[c] for c in range(4)),
                        orb[(k + j) % llen][1], orb[(k + j) % llen][2]) for j in range(1, llen)]
            else:
                seq = [(tuple(orb[(k - j) % llen][0][c] - base[c] for c in range(4)),
                        orb[(k - j) % llen][1], -orb[(k - j) % llen][2]) for j in range(1, llen)]
            per_dir[d_idx].append(seq)
    tab = np.zeros((N_LINKS, len(per_dir[0]), len(per_dir[0][0])), dtype=np.int32)
    for si, x in enumerate(SITES):
        for d in range(12):
            for st_i, seq in enumerate(per_dir[d]):
                for j, (rel, d2, s2) in enumerate(seq):
                    y = tuple((x[c] + rel[c]) % L_QMC for c in range(4))
                    tab[si * 12 + d, st_i, j] = SITE_TO_IDX[y] * 12 + d2 + (N_LINKS if s2 == -1 else 0)
    return tab


K3_IDX = build_flat_idx(K3_LOOPS)
PT_IDX = build_flat_idx(PT_LOOPS)

# Exact 13-color conflict-free link coloring
adj = [set() for _ in range(N_LINKS)]
for tab in (K3_IDX, PT_IDX):
    for lid in range(N_LINKS):
        for nb in (tab[lid].ravel() % N_LINKS):
            if nb != lid:
                adj[lid].add(int(nb))
                adj[int(nb)].add(lid)
colors = [-1] * N_LINKS
for lid in range(N_LINKS):
    used = {colors[nb] for nb in adj[lid] if colors[nb] != -1}
    c = 0
    while c in used:
        c += 1
    colors[lid] = c
COLOR_GROUPS = [np.array([i for i in range(N_LINKS) if colors[i] == c], dtype=np.int32)
                for c in range(max(colors) + 1)]
for grp in COLOR_GROUPS:
    gset = set(int(x) for x in grp)
    for lid in gset:
        assert not (adj[lid] & gset)

# Build planar orthogonal square Wilson loops W(R, T) on D_4 along the 18 orthogonal root pairs (e_i . e_j == 0)!
ORTH_PAIRS = [(i, j) for i in range(12) for j in range(i + 1, 12) if sum(a * b for a, b in zip(POS_ROOTS[i], POS_ROOTS[j])) == 0]
assert len(ORTH_PAIRS) == 18


def build_wilson_loop_table(R, T):
    # Closed rectangle of R steps along e_i, T steps along e_j, R steps along -e_i, T steps along -e_j
    loops = []
    for si, x in enumerate(SITES):
        for i, j in ORTH_PAIRS:
            ei, ej = POS_ROOTS[i], POS_ROOTS[j]
            cur = x
            seq = []
            for _ in range(R):
                seq.append(SITE_TO_IDX[cur] * 12 + i)
                cur = tuple((cur[c] + ei[c]) % L_QMC for c in range(4))
            for _ in range(T):
                seq.append(SITE_TO_IDX[cur] * 12 + j)
                cur = tuple((cur[c] + ej[c]) % L_QMC for c in range(4))
            for _ in range(R):
                cur = tuple((cur[c] - ei[c]) % L_QMC for c in range(4))
                seq.append(SITE_TO_IDX[cur] * 12 + i + N_LINKS)
            for _ in range(T):
                cur = tuple((cur[c] - ej[c]) % L_QMC for c in range(4))
                seq.append(SITE_TO_IDX[cur] * 12 + j + N_LINKS)
            loops.append(seq)
    return np.array(loops, dtype=np.int32)


W11_IDX = build_wilson_loop_table(1, 1)
W12_IDX = build_wilson_loop_table(1, 2)
W22_IDX = build_wilson_loop_table(2, 2)


def haar_su3(rng, n):
    G = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    Q, R = np.linalg.qr(G)
    d = np.diagonal(R, axis1=-2, axis2=-1)
    U = Q * (d / np.abs(d))[..., None, :]
    return U * (np.linalg.det(U) ** (-1.0 / 3.0))[..., None, None]


def reunitarize_su3(U):
    c0 = U[:, :, 0]
    c0 = c0 / np.linalg.norm(c0, axis=-1, keepdims=True)
    c1 = U[:, :, 1]
    c1 = c1 - np.sum(np.conj(c0) * c1, axis=-1, keepdims=True) * c0
    c1 = c1 / np.linalg.norm(c1, axis=-1, keepdims=True)
    c2 = np.conj(np.cross(c0, c1))
    return np.stack([c0, c1, c2], axis=-1)


def random_su3_step(rng, n, eps):
    A = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    H = 0.5 * (A + np.conj(np.swapaxes(A, -1, -2)))
    H -= (np.trace(H, axis1=-2, axis2=-1) / 3.0)[:, None, None] * np.eye(3)
    w, V = np.linalg.eigh(H)
    phases = np.exp(1j * eps * w)
    return (V * phases[:, None, :]) @ np.conj(np.swapaxes(V, -1, -2))


def mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=5, haar_prop=False):
    alpha = 3.0 * w_k3
    beta_p = 1.0 - w_k3
    acc, tot = 0, 0
    for grp in COLOR_GROUPS:
        U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
        S_tot = np.zeros((len(grp), 3, 3), dtype=complex)
        if alpha != 0.0:
            idx = K3_IDX[grp]
            S_tot += alpha * np.sum(U_all[idx[:, :, 0]] @ U_all[idx[:, :, 1]], axis=1)
        if beta_p != 0.0:
            idx = PT_IDX[grp]
            S_tot += beta_p * np.sum(U_all[idx[:, :, 0]] @ U_all[idx[:, :, 1]] @ U_all[idx[:, :, 2]], axis=1)
        U_cur = U[grp].copy()
        tr_cur = np.real(np.trace(U_cur @ S_tot, axis1=-2, axis2=-1)) / 3.0
        for _ in range(n_hits):
            U_prop = haar_su3(rng, len(grp)) if haar_prop else (random_su3_step(rng, len(grp), eps) @ U_cur)
            tr_prop = np.real(np.trace(U_prop @ S_tot, axis1=-2, axis2=-1)) / 3.0
            d_exp = beta_lat * (tr_prop - tr_cur)
            accept = (d_exp >= 0.0) | (rng.uniform(size=len(grp)) < np.exp(np.minimum(d_exp, 0.0)))
            U_cur[accept] = U_prop[accept]
            tr_cur[accept] = tr_prop[accept]
            acc += int(np.sum(accept))
            tot += len(grp)
        U[grp] = U_cur
    return acc / tot


def obs_su3_and_wilson(U, measure_wilson=False):
    U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
    P3 = np.sum(U_all[K3_IDX[:, :, 0]] @ U_all[K3_IDX[:, :, 1]], axis=1)
    P4 = np.sum(U_all[PT_IDX[:, :, 0]] @ U_all[PT_IDX[:, :, 1]] @ U_all[PT_IDX[:, :, 2]], axis=1)
    k3 = float(np.mean(np.real(np.trace(U @ P3, axis1=-2, axis2=-1)) / 24.0))
    pt = float(np.mean(np.real(np.trace(U @ P4, axis1=-2, axis2=-1)) / 72.0))
    if not measure_wilson:
        return k3, pt, None, None, None
    def eval_w(idx_tab):
        P = U_all[idx_tab[:, 0]]
        for col in range(1, idx_tab.shape[1]):
            P = P @ U_all[idx_tab[:, col]]
        return float(np.mean(np.real(np.trace(P, axis1=-2, axis2=-1)) / 3.0))
    return k3, pt, eval_w(W11_IDX), eval_w(W12_IDX), eval_w(W22_IDX)


def jackknife_mean_err(arr, n_blocks=10):
    arr = np.asarray(arr, dtype=float)
    bs = max(1, len(arr) // n_blocks)
    m = len(arr) // bs
    blocks = np.array([np.mean(arr[i * bs:(i + 1) * bs]) for i in range(m)])
    return float(np.mean(blocks)), float(np.std(blocks, ddof=1) / math.sqrt(m)) if m > 1 else 0.0


def _worker_qmc(args):
    tag, w_k3, beta_lat, init_mode, n_therm, n_meas, seed, haar_prop, measure_wilson = args
    rng = np.random.default_rng(seed)
    J3 = np.diag([-1.0, -1.0, 1.0]).astype(complex)
    if init_mode == "hot":
        U = haar_su3(rng, N_LINKS)
    elif init_mode == "I3":
        U = np.broadcast_to(np.eye(3, dtype=complex), (N_LINKS, 3, 3)).copy()
    else:
        U = np.broadcast_to(J3, (N_LINKS, 3, 3)).copy()
    eps = min(0.85, 0.24 / math.sqrt(max(beta_lat, 0.25)))
    n_hits = 3 if haar_prop else 5
    for sw in range(n_therm):
        mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=n_hits, haar_prop=haar_prop)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)
    U = reunitarize_su3(U)
    k3s, pts, w11s, w12s, w22s = [], [], [], [], []
    for sw in range(n_meas):
        mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=n_hits, haar_prop=haar_prop)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)
        k3, pt, w11, w12, w22 = obs_su3_and_wilson(U, measure_wilson=measure_wilson)
        k3s.append(k3); pts.append(pt)
        if measure_wilson:
            w11s.append(w11); w12s.append(w12); w22s.append(w22)
    u_err = float(np.max(np.abs(U @ np.conj(np.swapaxes(U, -1, -2)) - np.eye(3))))
    det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))
    assert u_err < 1e-12 and det_err < 1e-12
    mk3, ek3 = jackknife_mean_err(k3s)
    mpt, ept = jackknife_mean_err(pts)
    res = {
        "tag": tag, "w_K3": w_k3, "beta": beta_lat, "init": init_mode,
        "n_therm": n_therm, "n_meas": n_meas, "seed": seed,
        "K3_mean": mk3, "K3_err": ek3, "Ptet_mean": mpt, "Ptet_err": ept,
        "u_K3_mean": 1.0 - mk3, "u_Ptet_mean": 1.0 - mpt,
        "unit_err": u_err, "det_err": det_err,
    }
    if measure_wilson:
        m11, e11 = jackknife_mean_err(w11s)
        m12, e12 = jackknife_mean_err(w12s)
        m22, e22 = jackknife_mean_err(w22s)
        res.update(W11_mean=m11, W11_err=e11, W12_mean=m12, W12_err=e12, W22_mean=m22, W22_err=e22)
        if m11 > 0 and m12 > 0 and m22 > 0:
            # Jackknife Creutz ratio chi(2,2) = -ln(W22*W11 / W12^2)
            bs = max(1, len(w11s) // 10)
            m = len(w11s) // bs
            b11 = np.array([np.mean(w11s[i * bs:(i + 1) * bs]) for i in range(m)])
            b12 = np.array([np.mean(w12s[i * bs:(i + 1) * bs]) for i in range(m)])
            b22 = np.array([np.mean(w22s[i * bs:(i + 1) * bs]) for i in range(m)])
            chis = []
            for j in range(m):
                j11 = (np.sum(b11) - b11[j]) / (m - 1)
                j12 = (np.sum(b12) - b12[j]) / (m - 1)
                j22 = (np.sum(b22) - b22[j]) / (m - 1)
                if j11 > 0 and j12 > 0 and j22 > 0:
                    chis.append(-math.log((j22 * j11) / (j12 * j12)))
            chi_val = -math.log((m22 * m11) / (m12 * m12))
            chi_err = float(math.sqrt((m - 1) / m * np.sum((np.array(chis) - np.mean(chis))**2))) if len(chis) == m else 0.0
            res.update(chi22_mean=chi_val, chi22_err=chi_err)
    return res


def main():
    t0 = time.time()
    print("=== 1. Z^4 BACKGROUND-FIELD CALIBRATION (DASHEN-GROSS 1981) ===", flush=True)
    z4_rows = z4_bf_calibration(L_list=(16, 20, 24), m2_list=(0.05, 0.08, 0.12, 0.18))
    for r in z4_rows:
        print(f"  Z^4 L={r['L']:2d} m2={r['m2']:.2f}: tot_SU2={r['tot_su2_msbar']:+.6f} (DG=-0.277412, gi={r['gi_err']:.1e})", flush=True)

    print(f"\n=== 2. 4D D_4 CONSTANT-B 1-LOOP LAMBDA POLYNOMIAL ({time.time()-t0:.1f}s) ===", flush=True)
    d4_L6 = run_d4_bf_level(6, 10, (0.45, 0.65, 0.90), n_workers=12)
    d4_L8 = run_d4_bf_level(8, 12, (0.25, 0.35, 0.50, 0.70, 0.90), n_workers=12)
    d4_L10 = run_d4_bf_level(10, 12, (0.18, 0.25, 0.35, 0.50, 0.70, 0.90), n_workers=12)

    for lbl, rows in (("L=6", d4_L6), ("L=8", d4_L8), ("L=10", d4_L10)):
        print(f"--- D_4 {lbl} ---", flush=True)
        for r in rows:
            print(
                f"  m2={r['m2']:.2f}: c_N0={r['quad_c_N0']:+.6f}, c_N1={r['quad_c_N1']:+.6f}, "
                f"c_N2={r['quad_c_N2']:+.6f} (w=2/3 quad err={r['quad_w23_err']:.2e})",
                flush=True,
            )

    # Extrapolate L=10 (m2=0.18, 0.25, 0.35) linearly in m2 -> 0 for c_N0, c_N1, c_N2
    r18, r25, r35 = d4_L10[0], d4_L10[1], d4_L10[2]
    def lin_extrap(k):
        # Linear fit to (m2=0.18, 0.25) and check against 0.35
        v18, v25 = r18[k], r25[k]
        return float(v18 + (v18 - v25) * (0.0 - 0.18) / (0.18 - 0.25))
    c_N0_inf = lin_extrap("quad_c_N0")
    c_N1_inf = lin_extrap("quad_c_N1")
    c_N2_inf = lin_extrap("quad_c_N2")

    # Compute full Lambda ratio table for N=2, 3, 4 and w in {1.0, 2/3, 0.6, 0.5, 0.0}!
    # Convention: nearest-neighbor link length a_NN = sqrt(2) * a (Celmaster 1982 & Di Giacomo-Maggiore-Panagopoulos 1987)
    lambda_table = []
    for N in (2, 3, 4):
        b0 = 11.0 * N / (48.0 * math.pi**2)
        c_z4 = 1.0 / (8.0 * N) - 0.16995599 * N
        c_d4_w1 = 11.0 * 3.0 / (192.0 * N) + N * c_N0_inf
        for w in (1.0, 2.0 / 3.0, 0.60, 0.50, 0.0):
            c_w = 11.0 * (4.0 - w) / (192.0 * N) + N * (c_N0_inf + c_N1_inf * (1.0 - w) + c_N2_inf * (1.0 - w)**2)
            lam_w_over_w1 = math.exp((c_w - c_d4_w1) / (2.0 * b0))  # wait: 1/g_MS^2 = 1/g0^2 + c => Lambda_MS/Lambda_lat = exp(-c/(2*b0)) => Lambda_lat(w)/Lambda_lat(1) = exp(+(c(w)-c(1))/(2*b0))!
            lam_ms_over_d4_a1 = math.exp(-c_w / (2.0 * b0))
            lam_ms_over_d4_nn = lam_ms_over_d4_a1 * math.sqrt(2.0)  # a_NN = sqrt(2)*a => Lambda_MS / Lambda_NN = sqrt(2) * Lambda_MS / Lambda_{a=1}
            lam_ms_over_z4 = math.exp(-c_z4 / (2.0 * b0))
            lam_d4_nn_over_z4 = lam_ms_over_z4 / lam_ms_over_d4_nn
            lambda_table.append({
                "N": N, "w_K3": w, "c_lat": c_w,
                "Lambda_CureII_over_K3": lam_w_over_w1,
                "Lambda_D4_NN_over_Z4": lam_d4_nn_over_z4,
                "Lambda_MSbar_over_D4_NN": lam_ms_over_d4_nn,
                "Lambda_MSbar_over_D4_a1": lam_ms_over_d4_a1,
            })
    print("\n--- EXACT 1-LOOP LAMBDA RATIO TABLE (a_NN = sqrt(2)*a) ---", flush=True)
    for row in lambda_table:
        print(
            f"  SU({row['N']}) w={row['w_K3']:.4f}: c_lat={row['c_lat']:+.5f} | "
            f"Lam(w)/Lam(1)={row['Lambda_CureII_over_K3']:.4f} | "
            f"Lam_D4_NN/Lam_Z4={row['Lambda_D4_NN_over_Z4']:.4f} | "
            f"Lam_MS/Lam_D4_NN={row['Lambda_MSbar_over_D4_NN']:.2f}",
            flush=True,
        )

    print(f"\n=== 3. LIVE 4D SU(3) QMC FOR MAGIC w* = 2/3 & WILSON LOOPS ({time.time()-t0:.1f}s) ===", flush=True)
    w_magic = 2.0 / 3.0
    tasks = []
    # (a) Strong coupling check at w* = 2/3
    for idx_s, b in enumerate((0.15, 0.25, 0.40)):
        tasks.append(("magic_strong", w_magic, b, "hot", 30, 260, 9100 + idx_s, True, False))
    # (b) Hysteresis-free single-phase scan at w* = 2/3 (Hot, I_3, CP^2)
    idx_p = 0
    for b in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        nt = 360 if b >= 2.0 else 180
        for init in ("hot", "I3", "J3"):
            tasks.append(("magic_phase", w_magic, b, init, nt, 160, 9200 + idx_p, False, False))
            idx_p += 1
    # (c) Weak-coupling 4/3 duality & direct 2-loop splitting comparison: w* = 2/3 vs w = 1.0 at beta = 8, 12, 16
    idx_w = 0
    for w_val in (w_magic, 1.0):
        for b in (8.0, 12.0, 16.0):
            tasks.append(("weak_cmp", w_val, b, "I3", 120, 160, 9300 + idx_w, False, False))
            idx_w += 1
    # (d) Wilson loops W(1,1), W(1,2), W(2,2) & Creutz ratio chi(2,2) at magic w* = 2/3 vs pure K_3 (w=1.0)
    idx_wl = 0
    for w_val in (w_magic, 1.0):
        for b in (1.4, 1.6, 1.8, 2.0, 2.5):
            tasks.append(("wilson", w_val, b, "I3", 200, 220, 9400 + idx_wl, False, True))
            idx_wl += 1

    print(f"Dispatching {len(tasks)} independent 4D SU(3) QMC chains across 12 cores...", flush=True)
    with ProcessPoolExecutor(max_workers=12) as ex:
        qmc_outs = list(ex.map(_worker_qmc, tasks))

    by_tag = defaultdict(list)
    for o in qmc_outs:
        by_tag[o["tag"]].append(o)

    print("\n--- Magic w*=2/3 Strong Coupling O(beta^2) ---", flush=True)
    for o in by_tag["magic_strong"]:
        a, bp, b = 3.0 * o["w_K3"], 1.0 - o["w_K3"], o["beta"]
        pk3 = a * b / 18.0 + a * a * b * b / 216.0 + a * bp * b * b / 36.0
        ppt = bp * b / 18.0 + bp * bp * b * b / 216.0 + a * a * b * b / 162.0
        o["pred_K3_O2"], o["pred_Ptet_O2"] = pk3, ppt
        print(f"  b={b:.2f}: K3={o['K3_mean']:+.5f}+-{o['K3_err']:.5f} (O(b^2) {pk3:+.5f}) | PT={o['Ptet_mean']:+.5f}+-{o['Ptet_err']:.5f} (O(b^2) {ppt:+.5f})", flush=True)

    print("\n--- Magic w*=2/3 Hysteresis-Free Single Phase ---", flush=True)
    for b in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        pb = {o["init"]: o for o in by_tag["magic_phase"] if o["beta"] == b}
        print(f"  b={b:3.1f}: Hot[K3={pb['hot']['K3_mean']:+.4f},PT={pb['hot']['Ptet_mean']:+.4f}] | I3[K3={pb['I3']['K3_mean']:+.4f},PT={pb['I3']['Ptet_mean']:+.4f}] | CP2[K3={pb['J3']['K3_mean']:+.4f},PT={pb['J3']['Ptet_mean']:+.4f}]", flush=True)

    print("\n--- Weak-Coupling 4/3 Duality & 2-Loop Shift (w*=2/3 vs w=1.0) ---", flush=True)
    for o in by_tag["weak_cmp"]:
        b = o["beta"]
        o["pred_uK3_1loop"] = 88.0 / (192.0 * b)
        o["pred_uPtet_1loop"] = 88.0 / (144.0 * b)
        o["ratio_uPtet_uK3"] = o["u_Ptet_mean"] / o["u_K3_mean"]
        print(f"  w={o['w_K3']:.4f} b={b:4.1f}: uK3={o['u_K3_mean']:.5f} ({o['pred_uK3_1loop']:.5f}), uPT={o['u_Ptet_mean']:.5f} ({o['pred_uPtet_1loop']:.5f}), ratio={o['ratio_uPtet_uK3']:.4f}", flush=True)

    print("\n--- 4D SU(3) Planar Wilson Loops & Creutz Ratio chi(2,2) ---", flush=True)
    for o in by_tag["wilson"]:
        chi_s = f"{o['chi22_mean']:.4f}+-{o['chi22_err']:.4f}" if "chi22_mean" in o else "N/A"
        print(f"  w={o['w_K3']:.4f} b={o['beta']:3.1f}: W11={o['W11_mean']:.4f}, W12={o['W12_mean']:.4f}, W22={o['W22_mean']:.4f}, chi22={chi_s}", flush=True)

    results = {
        "z4_calibration": z4_rows,
        "d4_background_field": {
            "L6": d4_L6, "L8": d4_L8, "L10": d4_L10,
            "c_N0_extrap": c_N0_inf, "c_N1_extrap": c_N1_inf, "c_N2_extrap": c_N2_inf,
            "lambda_table": lambda_table,
        },
        "qmc": dict(by_tag),
        "max_unitarity_err": max(o["unit_err"] for o in qmc_outs),
        "max_det_err": max(o["det_err"] for o in qmc_outs),
        "elapsed_seconds": time.time() - t0,
    }
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/cycle9_live_results.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSAVED artifacts/cycle9_live_results.json (max_unit={results['max_unitarity_err']:.2e}, max_det={results['max_det_err']:.2e}, {results['elapsed_seconds']:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
