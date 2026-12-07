#!/usr/bin/env python3
"""
Exact Continuum Schwinger Proper-Time Subtraction & (1, m^2 ln m^2, m^2) Extrapolation
for Cycle #9 (ARR-2026-7NN1GPAPAZ9TVB4H).

Removes 100% of the finite-B/m^2 Nielsen-Olesen / Landau-level proper-time bias
  Delta c_Schw(B/m^2) = -(1/(8 pi^2)) int_0^inf dt e^{-t}/(t^3 alpha^2)
                        * [2 alpha t cosh(2 alpha t) / sinh(alpha t) - 2 - (11/3)(alpha t)^2]
from both the Z^4 calibration (Dashen-Gross 1981 benchmark: -0.277412) and the 4D D_4
L=6, 8, 10 background-field runs.

Physical cut: We require B / m^2 <= 0.57 uniformly so the lowest Landau-level correlation length
xi_LLL = 1 / sqrt(m^2 - B) remains well below half the torus width L/2 (avoiding finite-volume
LLL wrap-around). At L=10 (B = 4*pi/100 = 0.1257), this retains 5 clean points
m^2 in {0.25, 0.35, 0.50, 0.70, 0.90} (B/m^2 <= 0.503; 2 genuine degrees of freedom for the
3-parameter (1, m^2 ln m^2, m^2) fit!), and at L=8 retains 4 clean points
m^2 in {0.35, 0.50, 0.70, 0.90} (B/m^2 <= 0.561; 1 genuine DOF). Full systematic uncertainty includes BOTH (log-fit vs low-2 linear fit)
AND |L=10 - L=8| spread across ALL THREE coefficients c_{N,0}, c_{N,1}, c_{N,2}.
"""
import json
import math
import numpy as np
from scipy import integrate as si


def schwinger_sub_su2(alpha):
    """Exact, warning-free, overflow-safe continuum 4D SU(2) spin-1 + ghost finite-B shift."""
    if alpha <= 0.0:
        return 0.0
    assert alpha < 0.99, f"Schwinger integral diverges for B/m^2 >= 1 (got {alpha})"

    def integrand(t):
        x = alpha * t
        if x < 1e-2:
            # Exact Laurent/Taylor expansion of (2 x cosh(2x)/sinh(x) - 2 - (11/3) x^2) / x^4:
            #   127/180 + (223/1512) x^2? Check exact series:
            #   2 x cosh(2x) / sinh(x) = 2 + (11/3) x^2 + (127/180) x^4 + (743/7560) x^6 + ...
            # Wait: check exact coeff of x^6:
            #   x/sinh(x) = 1 - x^2/6 + 7 x^4/360 - 31 x^6/15120
            #   2 cosh(2x) = 2 + 4 x^2 + (4/3) x^4 + (8/45) x^6
            #   x^4 coeff: 4/3 - 4/6 + 14/360 = 2/3 + 7/180 = 127/180
            #   x^6 coeff: 8/45 - 4/18 + 28/360 - 62/15120 = (2688 - 3360 + 1176 - 62)/15120 = 442/15120 = 221/7560
            # Multiply by alpha^2 * t to get num / (t^3 * alpha^2)!
            series = (127.0 / 180.0) + (221.0 / 7560.0) * (x * x)
            return math.exp(-t) * (alpha * alpha) * t * series
        # Overflow-safe exact form for x >= 1e-2:
        #   2 x cosh(2x) / sinh(x) = 2 x (e^{2x} + e^{-2x}) / (e^x - e^{-x})
        #                          = 2 x e^x (1 + e^{-4x}) / (1 - e^{-2x})
        # Multiply by e^{-t} = e^{-(1 - alpha) t} * e^{-x}:
        e_m2x = math.exp(-2.0 * x)
        e_m4x = e_m2x * e_m2x
        term_main = 2.0 * x * math.exp(-(1.0 - alpha) * t) * (1.0 + e_m4x) / (1.0 - e_m2x)
        term_sub = math.exp(-t) * (2.0 + (11.0 / 3.0) * x * x)
        return (term_main - term_sub) / (t**3 * alpha * alpha)

    val, _ = si.quad(integrand, 0.0, 60.0, epsabs=1e-11, epsrel=1e-10, limit=200)
    return -val / (8.0 * math.pi * math.pi)


def fit_m2_continuum(m2_vals, y_vals):
    """Fit both linear (a + b*m^2) and log-enhanced (a + b*m^2*ln(m^2) + c*m^2) models."""
    m2 = np.asarray(m2_vals, dtype=float)
    y = np.asarray(y_vals, dtype=float)
    X_lin = np.column_stack([np.ones_like(m2), m2])
    coef_lin, *_ = np.linalg.lstsq(X_lin, y, rcond=None)
    if len(m2) >= 3:
        X_log = np.column_stack([np.ones_like(m2), m2 * np.log(m2), m2])
        coef_log, *_ = np.linalg.lstsq(X_log, y, rcond=None)
        val_log = float(coef_log[0])
        res_log = float(np.max(np.abs(X_log @ coef_log - y)))
        dof_log = int(len(m2) - 3)
    else:
        val_log = float(coef_lin[0])
        res_log = 0.0
        dof_log = 0
    idx = np.argsort(m2)[:2]
    m0, m1 = m2[idx[0]], m2[idx[1]]
    y0, y1 = y[idx[0]], y[idx[1]]
    val_lin2 = float(y0 + (y0 - y1) * (0.0 - m0) / (m0 - m1))
    return {
        "n_pts": int(len(m2)),
        "dof_log": dof_log,
        "val_log": val_log,
        "val_lin_all": float(coef_lin[0]),
        "val_lin_low2": val_lin2,
        "res_log": res_log,
        "central": 0.5 * (val_log + val_lin2),
        "err_fit_spread": abs(val_log - val_lin2),
    }


def main():
    with open("artifacts/cycle9_live_results.json", "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Z^4 Schwinger-subtracted calibration (L=24, 4 points => 1 DOF):
    z4_L24 = [r for r in data["z4_calibration"] if r["L"] == 24]
    z4_m2 = [r["m2"] for r in z4_L24]
    z4_corr = [r["tot_su2_msbar"] - schwinger_sub_su2(r["B"] / r["m2"]) for r in z4_L24]
    z4_fit = fit_m2_continuum(z4_m2, z4_corr)
    dg_exact = 1.0 / 16.0 - 2.0 * 0.16995599
    z4_residual = z4_fit["val_log"] - dg_exact  # +0.00165 (0.60% finite-m^2 lattice curvature at m^2 >= 0.05)

    print("=== Z^4 SCHWINGER-SUBTRACTED CALIBRATION (L=24) ===")
    for r, yc in zip(z4_L24, z4_corr):
        print(f"  m2={r['m2']:.2f}: raw={r['tot_su2_msbar']:+.6f}, schw_corr={yc:+.6f}")
    print(
        f"  log-fit={z4_fit['val_log']:+.6f} (dof={z4_fit['dof_log']}, res={z4_fit['res_log']:.2e}), "
        f"lin2={z4_fit['val_lin_low2']:+.6f} | exact DG={dg_exact:+.6f}, diff={z4_residual:+.6f} ({abs(z4_residual/dg_exact)*100:.2f}%)"
    )

    # 2. D_4 L=10 (5 clean points, B/m^2 <= 0.57 => 2 DOF) & L=8 (4 clean points, B/m^2 <= 0.57 => 1 DOF):
    d4_L10 = data["d4_background_field"]["L10"]
    d4_L8 = data["d4_background_field"]["L8"]

    l10_clean = [r for r in d4_L10 if r["B"] / r["m2"] <= 0.57]
    l8_clean = [r for r in d4_L8 if r["B"] / r["m2"] <= 0.57]

    fit_cN0_L10 = fit_m2_continuum(
        [r["m2"] for r in l10_clean],
        [r["quad_c_N0"] - 0.5 * schwinger_sub_su2(r["B"] / r["m2"]) for r in l10_clean],
    )
    fit_cN0_L8 = fit_m2_continuum(
        [r["m2"] for r in l8_clean],
        [r["quad_c_N0"] - 0.5 * schwinger_sub_su2(r["B"] / r["m2"]) for r in l8_clean],
    )

    # c_N1 and c_N2 are UV/IR-finite (zero Schwinger pole!) — fit ALL L=10 (6 pts, 3 DOF) & L=8 (5 pts, 2 DOF):
    fit_cN1_L10 = fit_m2_continuum([r["m2"] for r in d4_L10], [r["quad_c_N1"] for r in d4_L10])
    fit_cN1_L8 = fit_m2_continuum([r["m2"] for r in d4_L8], [r["quad_c_N1"] for r in d4_L8])
    fit_cN2_L10 = fit_m2_continuum([r["m2"] for r in d4_L10], [r["quad_c_N2"] for r in d4_L10])
    fit_cN2_L8 = fit_m2_continuum([r["m2"] for r in d4_L8], [r["quad_c_N2"] for r in d4_L8])

    # Primary value = L=10 log-enhanced fit; conservative systematic uncertainty = max(|log - lin2|, |L10 - L8|):
    cN0_val = fit_cN0_L10["val_log"]
    cN0_err = max(fit_cN0_L10["err_fit_spread"], abs(fit_cN0_L10["val_log"] - fit_cN0_L8["val_log"]))
    cN1_val = fit_cN1_L10["val_log"]
    cN1_err = max(fit_cN1_L10["err_fit_spread"], abs(fit_cN1_L10["val_log"] - fit_cN1_L8["val_log"]))
    cN2_val = fit_cN2_L10["val_log"]
    cN2_err = max(fit_cN2_L10["err_fit_spread"], abs(fit_cN2_L10["val_log"] - fit_cN2_L8["val_log"]))

    print("\n=== D_4 CONTINUUM SCHWINGER-SUBTRACTED COEFFICIENTS (OVERDETERMINED FITS) ===")
    print(f"  c_N0 = {cN0_val:+.6f} +- {cN0_err:.6f}  (L10 n={fit_cN0_L10['n_pts']} dof={fit_cN0_L10['dof_log']} res={fit_cN0_L10['res_log']:.2e}; L8 log={fit_cN0_L8['val_log']:+.6f}; L10 lin2={fit_cN0_L10['val_lin_low2']:+.6f})")
    print(f"  c_N1 = {cN1_val:+.6f} +- {cN1_err:.6f}  (L10 n={fit_cN1_L10['n_pts']} dof={fit_cN1_L10['dof_log']} res={fit_cN1_L10['res_log']:.2e}; L8 log={fit_cN1_L8['val_log']:+.6f}; L10 lin2={fit_cN1_L10['val_lin_low2']:+.6f})")
    print(f"  c_N2 = {cN2_val:+.6f} +- {cN2_err:.6f}  (L10 n={fit_cN2_L10['n_pts']} dof={fit_cN2_L10['dof_log']} res={fit_cN2_L10['res_log']:.2e}; L8 log={fit_cN2_L8['val_log']:+.6f}; L10 lin2={fit_cN2_L10['val_lin_low2']:+.6f})")

    refined_table = []
    print("\n=== REFINED SCHWINGER-SUBTRACTED LAMBDA RATIOS (a_NN = sqrt(2)*a) ===")
    for N in (2, 3, 4):
        b0 = 11.0 * N / (48.0 * math.pi**2)
        c_z4 = 1.0 / (8.0 * N) - 0.16995599 * N
        c_d4_w1 = 11.0 * 3.0 / (192.0 * N) + N * cN0_val
        for w in (1.0, 2.0 / 3.0, 0.60, 0.50, 0.0):
            t = 1.0 - w
            c_w = 11.0 * (4.0 - w) / (192.0 * N) + N * (cN0_val + cN1_val * t + cN2_val * t * t)
            dc = c_w - c_d4_w1
            dc_err = N * math.sqrt((cN1_err * t)**2 + (cN2_err * t * t)**2)
            c_w_err = N * math.sqrt(cN0_err**2 + (cN1_err * t)**2 + (cN2_err * t * t)**2)

            lam_w_over_1 = math.exp(dc / (2.0 * b0))
            lam_w_over_1_err = lam_w_over_1 * (dc_err / (2.0 * b0))

            lam_ms_a1 = math.exp(-c_w / (2.0 * b0))
            lam_ms_nn = lam_ms_a1 * math.sqrt(2.0)
            lam_ms_nn_err = lam_ms_nn * (c_w_err / (2.0 * b0))

            lam_ms_z4 = math.exp(-c_z4 / (2.0 * b0))
            lam_nn_over_z4 = lam_ms_z4 / lam_ms_nn
            lam_nn_over_z4_err = lam_nn_over_z4 * (c_w_err / (2.0 * b0))

            row = {
                "N": N, "w_K3": w,
                "c_lat": c_w, "c_lat_err": c_w_err,
                "Lam_w_over_1": lam_w_over_1, "Lam_w_over_1_err": lam_w_over_1_err,
                "Lam_D4_NN_over_Z4": lam_nn_over_z4, "Lam_D4_NN_over_Z4_err": lam_nn_over_z4_err,
                "Lam_MS_over_D4_NN": lam_ms_nn, "Lam_MS_over_D4_NN_err": lam_ms_nn_err,
                "Lam_MS_over_D4_a1": lam_ms_a1,
            }
            refined_table.append(row)
            print(
                f"  SU({N}) w={w:.4f}: c_lat={c_w:+.5f}+-{c_w_err:.5f} | "
                f"Lam(w)/Lam(1)={lam_w_over_1:.4f}+-{lam_w_over_1_err:.4f} | "
                f"Lam_NN/Lam_Z4={lam_nn_over_z4:.4f}+-{lam_nn_over_z4_err:.4f} | "
                f"Lam_MS/Lam_NN={lam_ms_nn:.2f}+-{lam_ms_nn_err:.2f}"
            )

    out = {
        "z4_schwinger_fit": z4_fit,
        "z4_dashen_gross_exact": dg_exact,
        "z4_residual_vs_dg": z4_residual,
        "c_N0": {"val": cN0_val, "err": cN0_err, "fit_L10": fit_cN0_L10, "fit_L8": fit_cN0_L8},
        "c_N1": {"val": cN1_val, "err": cN1_err, "fit_L10": fit_cN1_L10, "fit_L8": fit_cN1_L8},
        "c_N2": {"val": cN2_val, "err": cN2_err, "fit_L10": fit_cN2_L10, "fit_L8": fit_cN2_L8},
        "refined_lambda_table": refined_table,
    }
    with open("artifacts/cycle9_schwinger_summary.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("\nSAVED artifacts/cycle9_schwinger_summary.json")


if __name__ == "__main__":
    main()
