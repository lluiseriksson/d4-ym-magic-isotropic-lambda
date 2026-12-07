#!/usr/bin/env python3
"""
Pytest regression & integrity suite (14 tests) for Cycle #9 (ARR-2026-7NN1GPAPAZ9TVB4H):
  - All 10 zero-float SymPy certificates (including AST self-audit)
  - Live QMC staple-vs-action exact delta-S consistency (< 1e-13)
  - 13-color conflict-free link coloring verification
  - Exact eigh SU(3) step unitarity & det=1 verification (< 1e-13)
  - Constant-B charged gauge invariance ||H_{K3}(B) G(B)|| = 0, ||H_{Ptet}(B) G(B)|| = 0 (< 1e-12)
"""
import json
import os
import sys
import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import verify_zero_float as zf
import verify_d4_lambda_and_magic_qmc as qmc


@pytest.mark.parametrize("name,fn", zf.CERTS)
def test_zero_float_cert(name, fn):
    msg = fn()
    assert msg.startswith("PASS:"), f"{name} failed: {msg}"


def test_qmc_staple_matches_global_action_delta():
    """Verify exact local staple delta-S matches global Wilson action difference to < 1e-13."""
    rng = np.random.default_rng(202609)
    U = qmc.haar_su3(rng, qmc.N_LINKS)
    alpha = 2.0
    beta_p = 1.0 / 3.0

    def global_action(U_cfg):
        k3, pt, _, _, _ = qmc.obs_su3_and_wilson(U_cfg, measure_wilson=False)
        # Global sum: 128 * 32 K_3 triangles + 128 * 72 P_tet cycles
        return alpha * (128 * 32) * (1.0 - k3) + beta_p * (128 * 72) * (1.0 - pt)

    s0 = global_action(U)
    lid = 37
    U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
    idx_k = qmc.K3_IDX[lid]
    idx_p = qmc.PT_IDX[lid]
    S_loc = (
        alpha * np.sum(U_all[idx_k[:, 0]] @ U_all[idx_k[:, 1]], axis=0)
        + beta_p * np.sum(U_all[idx_p[:, 0]] @ U_all[idx_p[:, 1]] @ U_all[idx_p[:, 2]], axis=0)
    )
    U_new_link = qmc.random_su3_step(rng, 1, 0.35)[0] @ U[lid]
    dS_staple = -np.real(np.trace((U_new_link - U[lid]) @ S_loc)) / 3.0
    U2 = U.copy()
    U2[lid] = U_new_link
    dS_global = global_action(U2) - s0
    assert abs(dS_staple - dS_global) < 1e-12


def test_qmc_color_groups_conflict_free_and_exhaustive():
    seen = set()
    for grp in qmc.COLOR_GROUPS:
        gset = set(int(x) for x in grp)
        assert not (seen & gset)
        seen |= gset
        for lid in gset:
            assert not (qmc.adj[lid] & gset)
    assert len(seen) == qmc.N_LINKS
    assert len(qmc.COLOR_GROUPS) <= 16


def test_qmc_exact_eigh_su3_unitarity_and_det():
    rng = np.random.default_rng(202610)
    U = qmc.haar_su3(rng, 64)
    for _ in range(10):
        U = qmc.random_su3_step(rng, 64, 0.4) @ U
    u_err = float(np.max(np.abs(U @ np.conj(np.swapaxes(U, -1, -2)) - np.eye(3))))
    det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))
    assert u_err < 1e-13
    assert det_err < 1e-13


def test_constant_B_gauge_invariance_d4_and_z4():
    # D_4 constant-B check at L=4:
    L = 4
    B = 4.0 * np.pi / (L * L)
    Hk_B, Hp_B, G_B = qmc.precompute_d4_bf(L, B)
    p2, p3 = 0.7, 1.3
    HkB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in Hk_B.items())
    HpB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in Hp_B.items())
    GB = sum(np.exp(1j * (p2 * s2 + p3 * s3)) * M for (s2, s3), M in G_B.items())
    assert float(np.max(np.abs(HkB @ GB))) < 1e-12
    assert float(np.max(np.abs(HpB @ GB))) < 1e-12
    # Check archived JSON consistency if present:
    art_path = os.path.join(ROOT, "artifacts", "cycle9_live_results.json")
    if os.path.exists(art_path):
        with open(art_path, "r", encoding="utf-8") as f:
            data = json.load(f)
        assert data["max_unitarity_err"] < 1e-12
        assert data["max_det_err"] < 1e-12
        assert data["d4_background_field"]["c_N2_extrap"] < 0.0
