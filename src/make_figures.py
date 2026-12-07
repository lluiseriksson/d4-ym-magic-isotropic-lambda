#!/usr/bin/env python3
"""
Generate 3 publication-grade Type-42 vector PDF figures for Cycle #9
(ARR-2026-7NN1GPAPAZ9TVB4H):
  1. figs/fig1_magic_isotropy_and_lambda.pdf
  2. figs/fig2_magic_su3_phase_and_duality.pdf
  3. figs/fig3_wilson_loops_and_triality.pdf
"""
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.9,
})

os.makedirs("figs", exist_ok=True)


def load_data():
    with open("artifacts/cycle9_live_results.json", "r", encoding="utf-8") as f:
        live = json.load(f)
    with open("artifacts/cycle9_schwinger_summary.json", "r", encoding="utf-8") as f:
        schw = json.load(f)
    return live, schw


def make_fig1(live, schw):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.05))
    ws = np.linspace(0.0, 1.0, 201)

    # Panel (a): Exact O(a^4 F^4) rotational-breaking coefficients vs w_{K_3}
    c_S4 = 3.0 - 4.5 * ws
    c_Acub_scaled = (36.0 - 54.0 * ws) / 12.0  # identical line (exact 12:1 proportionality!)
    ax1.axvspan(0.0, 0.5, color="#f8d7da", alpha=0.45, label=r"Subcritical ($w_{K_3} < \frac{1}{2}$: $\mathbb{CP}^2$ false vacua)")
    ax1.axvspan(0.5, 1.0, color="#d4edda", alpha=0.45, label=r"Supercritical ($w_{K_3} > \frac{1}{2}$: unique $I_N$ vacuum)")
    ax1.axhline(0.0, color="#444444", ls="--", lw=0.9)
    ax1.axvline(0.5, color="#b2182b", ls=":", lw=1.2)
    ax1.plot(ws, c_S4, color="#1b4f72", lw=2.3, label=r"$c_{S_4}(w_{K_3}) = \frac{1}{12} c_{\mathcal{A}_{\mathrm{cub}}}(w_{K_3}) = 3 - \frac{9}{2} w_{K_3}$")
    ax1.scatter([2.0 / 3.0], [0.0], s=85, color="#d95f02", edgecolor="black", zorder=6,
                label=r"Magic isotropic point $w_{K_3}^* = \frac{2}{3}$ ($\alpha=2, \beta_P=\frac{1}{3}$)")
    ax1.annotate(
        r"$w_{K_3}^* = \frac{2}{3}$" + "\n" + r"$O(a^4 F^4)$ $\mathrm{SO}(4)$-isotropic",
        xy=(2.0 / 3.0, 0.0), xytext=(0.55, 1.45),
        arrowprops=dict(arrowstyle="->", color="#d95f02", lw=1.3),
        fontsize=8.5, fontweight="bold", color="#9c3d00",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff8e7", ec="#d95f02", lw=0.8),
    )
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-1.85, 3.35)
    ax1.set_xlabel(r"Cure II triangle weight $w_{K_3} = \alpha / 3$")
    ax1.set_ylabel(r"Quartic $W(D_4)$ anisotropy coefficient")
    ax1.set_title(r"(a) Simultaneous Cancellation of $S_4$ and $\mathcal{A}_{\mathrm{cub}}$ at $w_{K_3}^* = 2/3$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax1.grid(alpha=0.25)

    # Panel (b): Exact concave quadratic Lambda ratio Lambda_{Cure II}(w) / Lambda_{K_3} for SU(2), SU(3), SU(4)
    cN0 = schw["c_N0"]["val"]
    cN1 = schw["c_N1"]["val"]
    cN2 = schw["c_N2"]["val"]
    styles = [(2, "#2b83ba", "-"), (3, "#d7191c", "-"), (4, "#1a9641", "--")]
    for N, col, ls in styles:
        b0 = 11.0 * N / (48.0 * math.pi**2)
        t = 1.0 - ws
        dc = 11.0 * t / (192.0 * N) + N * (cN1 * t + cN2 * t * t)
        lam_ratio = np.exp(dc / (2.0 * b0))
        ax2.plot(ws, lam_ratio, color=col, ls=ls, lw=2.1, label=rf"$\mathrm{{SU}}({N})$")
        # Mark w*=2/3
        t_m = 1.0 / 3.0
        dc_m = 11.0 * t_m / (192.0 * N) + N * (cN1 * t_m + cN2 * t_m * t_m)
        ax2.scatter([2.0 / 3.0], [math.exp(dc_m / (2.0 * b0))], s=45, color=col, edgecolor="black", zorder=5)

    ax2.axvline(2.0 / 3.0, color="#d95f02", ls="--", lw=1.1, label=r"Magic $w_{K_3}^* = \frac{2}{3}$")
    ax2.axvline(0.5, color="#b2182b", ls=":", lw=1.1, label=r"Critical $w_{K_3} = \frac{1}{2}$")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.52, 1.05)
    ax2.set_xlabel(r"Cure II triangle weight $w_{K_3}$")
    ax2.set_ylabel(r"$\Lambda_{D_4}^{\mathrm{Cure\,II}}(w_{K_3}) \,/\, \Lambda_{D_4}^{K_3}$")
    ax2.set_title(r"(b) All-$N$ One-Loop $\Lambda$-Parameter Curve ($c_{N,2} < 0$)")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax2.grid(alpha=0.25)

    fig.tight_layout(pad=1.2)
    fig.savefig("figs/fig1_magic_isotropy_and_lambda.pdf")
    plt.close(fig)


def make_fig2(live, schw):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.05))
    qmc = live["qmc"]

    # Panel (a): Magic w*=2/3 hysteresis-free collapse (Hot, I_3, CP^2) + strong coupling O(beta^2)
    ph = qmc["magic_phase"]
    st = qmc["magic_strong"]
    betas_p = sorted(set(r["beta"] for r in ph))
    for init, lbl, mk, col, off in [
        ("hot", r"Hot (Haar) start", "o", "#1f78b4", -0.04),
        ("I3", r"Cold $I_3$ start", "s", "#33a02c", 0.0),
        ("J3", r"$\mathbb{CP}^2$ ($J_3$) start", "^", "#e31a1c", +0.04),
    ]:
        ys_k3 = [next(r["K3_mean"] for r in ph if r["beta"] == b and r["init"] == init) for b in betas_p]
        es_k3 = [next(r["K3_err"] for r in ph if r["beta"] == b and r["init"] == init) for b in betas_p]
        ys_pt = [next(r["Ptet_mean"] for r in ph if r["beta"] == b and r["init"] == init) for b in betas_p]
        es_pt = [next(r["Ptet_err"] for r in ph if r["beta"] == b and r["init"] == init) for b in betas_p]
        ax1.errorbar(np.array(betas_p) + off, ys_k3, yerr=es_k3, fmt=mk + "-", color=col, lw=1.2, ms=5.2, capsize=2.5,
                     label=rf"$K_3$: {lbl}")
        ax1.errorbar(np.array(betas_p) + off, ys_pt, yerr=es_pt, fmt=mk + "--", color=col, lw=1.0, ms=4.5, alpha=0.68, capsize=2.0)

    # Strong coupling analytic O(beta^2) curves on [0, 0.5]
    b_sc = np.linspace(0.0, 0.55, 60)
    ax1.plot(b_sc, (1.0 / 9.0) * b_sc + (1.0 / 27.0) * b_sc**2, color="black", lw=1.5, ls=":", label=r"Exact $O(\beta^2)$ strong-coupling")
    ax1.plot(b_sc, (1.0 / 54.0) * b_sc + (49.0 / 1944.0) * b_sc**2, color="black", lw=1.3, ls=":")
    ax1.errorbar([r["beta"] for r in st], [r["K3_mean"] for r in st], yerr=[r["K3_err"] for r in st],
                 fmt="D", color="#6a3d9a", ms=4.5, capsize=2.0, label=r"Strong-coupling QMC ($K_3, P_{\mathrm{tet}}$)")
    ax1.errorbar([r["beta"] for r in st], [r["Ptet_mean"] for r in st], yerr=[r["Ptet_err"] for r in st],
                 fmt="D", color="#6a3d9a", ms=4.0, alpha=0.65, capsize=2.0)

    ax1.text(2.9, 0.87, r"Upper curves: $\langle P_{K_3}\rangle$", fontsize=8.3, color="#222222")
    ax1.text(2.9, 0.72, r"Lower curves: $\langle P_{\mathrm{tet}}\rangle$", fontsize=8.3, color="#444444")
    ax1.set_xlim(0.0, 5.25)
    ax1.set_ylim(-0.02, 1.02)
    ax1.set_xlabel(r"Inverse coupling $\beta$")
    ax1.set_ylabel(r"Normalized plaquette $\frac{1}{3}\langle\mathrm{Re}\,\mathrm{Tr}\,P\rangle$")
    ax1.set_title(r"(a) Hysteresis-Free Single Phase at Magic $w_{K_3}^* = 2/3$ ($\mathrm{SU}(3)$)")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)
    ax1.grid(alpha=0.25)

    # Panel (b): Weak-coupling 4/3 universal duality & 2-loop splitting w*=2/3 vs w=1
    wk = qmc["weak_cmp"]
    betas_w = sorted(set(r["beta"] for r in wk))
    inv_b = np.array([1.0 / b for b in betas_w])
    for w_val, lbl, mk, col in [
        (2.0 / 3.0, r"Magic $w_{K_3}^* = \frac{2}{3}$", "o", "#d95f02"),
        (1.0, r"Pure $K_3$ ($w_{K_3} = 1$)", "s", "#1b9e77"),
    ]:
        rows = [next(r for r in wk if abs(r["w_K3"] - w_val) < 1e-4 and r["beta"] == b) for b in betas_w]
        ratios = [r["u_Ptet_mean"] / r["u_K3_mean"] for r in rows]
        # Propagate jackknife errors on ratio
        rerrs = [
            (r["u_Ptet_mean"] / r["u_K3_mean"]) * math.sqrt((r["Ptet_err"] / r["u_Ptet_mean"])**2 + (r["K3_err"] / r["u_K3_mean"])**2)
            for r in rows
        ]
        ax2.errorbar(inv_b, ratios, yerr=rerrs, fmt=mk + "-", color=col, lw=1.8, ms=6.0, capsize=3.0, label=lbl)

    ax2.axhline(4.0 / 3.0, color="black", ls="--", lw=1.2, label=r"Universal 1-loop limit $\frac{4}{3} = 1.3333$")
    ax2.set_xlim(0.0, 0.145)
    ax2.set_xlabel(r"Weak-coupling expansion parameter $1/\beta$")
    ax2.set_ylabel(r"Plaquette deficit ratio $\langle u_{P_{\mathrm{tet}}}\rangle / \langle u_{K_3}\rangle$")
    ax2.set_title(r"(b) Universal $\frac{4}{3}$ Duality & 2-Loop Shift ($w^* = \frac{2}{3}$ vs $w = 1$)")
    ax2.legend(loc="best", frameon=True, framealpha=0.92)
    ax2.grid(alpha=0.25)

    fig.tight_layout(pad=1.2)
    fig.savefig("figs/fig2_magic_su3_phase_and_duality.pdf")
    plt.close(fig)


def make_fig3(live, schw):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.05))
    wl = live["qmc"]["wilson"]

    # Panel (a): 4D SU(3) planar orthogonal Wilson loops & Creutz ratio chi(2,2)
    betas_wl = sorted(set(r["beta"] for r in wl))
    for w_val, lbl_pref, mk, col in [
        (2.0 / 3.0, r"Magic $w^*=\frac{2}{3}$", "o", "#d95f02"),
        (1.0, r"Pure $K_3$ ($w=1$)", "s", "#1b9e77"),
    ]:
        rows = [next(r for r in wl if abs(r["w_K3"] - w_val) < 1e-4 and r["beta"] == b) for b in betas_wl]
        b_chi = [r["beta"] for r in rows if "chi22_mean" in r and r["chi22_mean"] > 0]
        y_chi = [r["chi22_mean"] for r in rows if "chi22_mean" in r and r["chi22_mean"] > 0]
        e_chi = [r["chi22_err"] for r in rows if "chi22_mean" in r and r["chi22_mean"] > 0]
        ax1.errorbar(b_chi, y_chi, yerr=e_chi, fmt=mk + "-", color=col, lw=1.9, ms=5.8, capsize=3.0,
                     label=rf"$\chi(2,2)$: {lbl_pref}")
        ax1.errorbar(betas_wl, [r["W11_mean"] for r in rows], yerr=[r["W11_err"] for r in rows],
                     fmt=mk + ":", color=col, lw=1.2, ms=4.5, alpha=0.72, capsize=2.0,
                     label=rf"$W(1,1)$: {lbl_pref}")

    ax1.set_xlabel(r"Inverse coupling $\beta$")
    ax1.set_ylabel(r"Creutz ratio $\chi(2,2)$ and planar square loop $W(1,1)$")
    ax1.set_title(r"(a) 4D $\mathrm{SU}(3)$ Planar Wilson Loops & Confinement $\chi(2,2)$")
    ax1.legend(loc="best", frameon=True, framealpha=0.92, fontsize=7.8)
    ax1.grid(alpha=0.25)

    # Panel (b): Exact Brillouin-zone spectrum of H_alt_tilde(p) via Triality Decomposition
    POS_ROOTS = np.array([
        [1,  1, 0,  0], [1, -1, 0,  0], [0, 0, 1,  1], [0, 0, 1, -1],
        [1,  0, 1,  0], [1,  0, -1, 0], [0, 1, 0,  1], [0, 1, 0, -1],
        [1,  0, 0,  1], [1,  0, 0, -1], [0, 1, 1,  0], [0, 1, -1, 0],
    ], dtype=float)
    E = POS_ROOTS
    G_shear = 6.0 * (6.0 * np.eye(12) - E @ E.T)

    def eval_Halt(p):
        c = np.cos(0.5 * (E @ p))
        s = np.sin(0.5 * (E @ p))
        H = np.diag(s) @ G_shear @ np.diag(s)
        for r in range(3):
            idx = slice(4 * r, 4 * r + 4)
            cr = c[idx]
            B4 = np.diag(24.0 * cr**2) + 6.0 * np.outer(cr, cr)
            for a in range(4):
                for b in range(4):
                    if a != b:
                        k, l = [x for x in range(4) if x != a and x != b]
                        B4[a, b] += 8.0 * cr[k] * cr[l]
            H[idx, idx] += B4
        # Subtract (3/2) v_tw v_tw^T = 6 c c^T
        H -= 6.0 * np.outer(c, c)
        return np.linalg.eigvalsh(H)

    pts = [
        (r"$\Gamma$", np.array([0.0, 0.0, 0.0, 0.0])),
        (r"$M^*$", np.array([math.pi, 0.0, 0.0, 0.0])),
        (r"$X$", np.array([math.pi, math.pi, 0.0, 0.0])),
        (r"$W$", np.array([math.pi / 2, math.pi / 2, math.pi / 2, math.pi / 2])),
        (r"$\Gamma$", np.array([0.0, 0.0, 0.0, 0.0])),
    ]
    n_seg = 40
    xs, evals = [], []
    ticks, tlabels = [0], [pts[0][0]]
    cur = 0
    for seg in range(len(pts) - 1):
        p0, p1 = pts[seg][1], pts[seg + 1][1]
        for k in range(n_seg):
            t = k / n_seg
            xs.append(cur + t)
            evals.append(eval_Halt((1.0 - t) * p0 + t * p1))
        cur += 1
        ticks.append(cur)
        tlabels.append(pts[seg + 1][0])
    xs.append(cur)
    evals.append(eval_Halt(pts[-1][1]))
    evals = np.array(evals)

    for band in range(12):
        if band == 0:
            ax2.plot(xs, evals[:, band], color="#777777", ls="--", lw=1.2, label=r"Twisted gauge mode $\lambda_1 \equiv 0$")
        elif band == 1:
            ax2.plot(xs, evals[:, band], color="#d7191c", lw=2.3, label=r"Physical gap $\lambda_2(p) \geq 8$ (attained at $M^*$)")
        else:
            ax2.plot(xs, evals[:, band], color="#2c7bb6", lw=0.95, alpha=0.72,
                     label=(r"Upper 10 coset bands ($\leq 72$)" if band == 2 else None))
    ax2.axhline(8.0, color="#d7191c", ls=":", lw=1.1)
    for tx in ticks[1:-1]:
        ax2.axvline(tx, color="#cccccc", lw=0.8)
    ax2.set_xticks(ticks)
    ax2.set_xticklabels(tlabels)
    ax2.set_xlim(0, cur)
    ax2.set_ylim(-2.0, 76.0)
    ax2.set_ylabel(r"Eigenvalues of $\tilde{H}_{\mathrm{alt}}(p)$")
    ax2.set_title(r"(b) Exact Triality Band Structure of $\tilde{H}_{\mathrm{alt}}(p)$ ($\lambda_2 \in [8, 72]$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.8)
    ax2.grid(alpha=0.2)

    fig.tight_layout(pad=1.2)
    fig.savefig("figs/fig3_wilson_loops_and_triality.pdf")
    plt.close(fig)


def main():
    live, schw = load_data()
    make_fig1(live, schw)
    make_fig2(live, schw)
    make_fig3(live, schw)
    print("GENERATED 3 VECTOR PDF FIGURES IN figs/")


if __name__ == "__main__":
    main()
