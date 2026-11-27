"""Generate 3 publication-grade 300-DPI figures for Paper 127."""

from __future__ import annotations

import json
from fractions import Fraction
from math import factorial
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def rank2_esp_np(uv_pairs):
    n = len(uv_pairs)
    u = np.array([a[0] + 1j * a[1] for a, _ in uv_pairs], dtype=complex)
    v = np.array([b[0] + 1j * b[1] for _, b in uv_pairs], dtype=complex)
    c = np.array([1.0 + 0j])
    for ui, vi in zip(u, v):
        c = np.convolve(c, [ui, vi])
    per_a = sum(factorial(k) * factorial(n - k) * (abs(c[k]) ** 2) for k in range(n + 1)).real
    P = np.zeros((n, n), dtype=complex)
    for i in range(n):
        p = np.array([1.0 + 0j])
        for j in range(n):
            if j != i:
                p = np.convolve(p, [u[j], v[j]])
        P[:, i] = p
    F = np.zeros((n, n), dtype=complex)
    for k in range(n):
        coeff = factorial(k) * factorial(n - 1 - k)
        uk = u * P[k, :]
        vk = v * P[k, :]
        F += coeff * (np.outer(uk, uk.conj()) + np.outer(vk, vk.conj()))
    return per_a, F


def helmert(n: int) -> np.ndarray:
    H = np.zeros((n, n - 1))
    for k in range(1, n):
        H[:k, k - 1] = 1.0
        H[k, k - 1] = -k
        H[:, k - 1] /= np.sqrt(k * (k + 1))
    return H


def fig1_circulant_spectrum_and_amgm_barrier() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Exact circulant Fourier eigenvalues lambda_m / per(A) at r = 1 for n = 4, 6, 8, 12
    c6 = json.loads((CERT_DIR / "cert06_circulant_exact_fourier_spectrum.json").read_text(encoding="utf-8"))
    by_n = {d["n"]: d for d in c6["dimensions"]}
    colors = {4: "#1f77b4", 6: "#2ca02c", 8: "#ff7f0e", 12: "#9467bd"}
    markers = {4: "o", 6: "s", 8: "^", 12: "D"}
    for n in [4, 6, 8, 12]:
        modes = by_n[n]["modes"]
        xs = [m["m"] / float(n) for m in modes]
        ys = [float(Fraction(m["ratio"])) for m in modes]
        ax1.plot(xs, ys, marker=markers[n], lw=1.8, ms=5.5, color=colors[n],
                 label=rf"$n = {n}$ (peak $\frac{{{n}}}{{{2*(n-1)}}}$)")

    ax1.axhline(1.0, color="#d62728", ls="--", lw=1.5, label=r"Bapat-Sunder threshold ($\lambda / \mathrm{per}(A) = 1$)")
    ax1.set_xlabel(r"Normalized Fourier mode $m / n$ ($1 \leq m \leq n - 1$)")
    ax1.set_ylabel(r"Spectral ratio $\lambda_m(F_A) / \mathrm{per}(A)$ at $r = 1$")
    ax1.set_title(r"(a) Exact Circulant Fourier Spectrum ($r = 1$)")
    ax1.set_xlim(0.02, 0.98)
    ax1.set_ylim(0.0, 1.08)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper center", ncol=2, framealpha=0.94, fontsize=7.6)

    # Panel B: Radial profile lambda_1(r) / per(A) vs r for n = 3, 5, 8, 12 + exact AM-GM envelope (n-1)^(-1/n)
    r_grid = np.linspace(0.02, 1.65, 350)
    for n, col in [(3, "#1f77b4"), (5, "#2ca02c"), (8, "#ff7f0e"), (12, "#9467bd")]:
        t = r_grid ** 2
        ratio = (n / (n - 1.0)) * t / (1.0 + t ** n)
        r_star = (n - 1.0) ** (-1.0 / (2.0 * n))
        sup_val = (n - 1.0) ** (-1.0 / n)
        ax2.plot(r_grid, ratio, lw=1.9, color=col,
                 label=rf"$n = {n}$ ($\sup = (n-1)^{{-1/n}} = {sup_val:.3f}$)")
        ax2.scatter([r_star], [sup_val], s=50, color=col, edgecolor="black", zorder=5)

    ax2.axhline(1.0, color="#d62728", ls="--", lw=1.5, label=r"Bapat-Sunder threshold $= 1$")
    ax2.set_xlabel(r"Radial amplitude $r > 0$ in $z_j = r\,e^{2\pi i j / n}$")
    ax2.set_ylabel(r"Peak non-trivial ratio $\lambda_1(F_A) / \mathrm{per}(A)$")
    ax2.set_title(r"(b) Exact AM-GM Radial Barrier (All $r > 0$, All $n \geq 3$)")
    ax2.set_xlim(0.0, 1.65)
    ax2.set_ylim(0.0, 1.08)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", framealpha=0.94, fontsize=7.2)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_circulant_spectrum_and_amgm_barrier.png", bbox_inches="tight")
    plt.close(fig)


def fig2_rank2_dimension_threshold_and_witnesses() -> None:
    c8 = json.loads((CERT_DIR / "cert08_refutation_rank2_n8_exact.json").read_text(encoding="utf-8"))
    c9 = json.loads((CERT_DIR / "cert09_refutation_rank2_n9_s1_compact.json").read_text(encoding="utf-8"))
    c10 = json.loads((CERT_DIR / "cert10_refutation_rank2_n9_general.json").read_text(encoding="utf-8"))
    c11 = json.loads((CERT_DIR / "cert11_refutation_rank2_n10_s2_high_margin.json").read_text(encoding="utf-8"))

    # Exact spectral ratios on 1^perp for our 4 Gaussian-integer witnesses + continuous rank-2 best for n=4..10
    def spec_max(uv):
        p, F = rank2_esp_np(uv)
        H = helmert(len(uv))
        return float(np.linalg.eigvalsh(H.T @ F @ H)[-1] / p)

    uv8 = list(zip(c8["u"], c8["v"]))
    uv9_s1 = [([1, 0], zi) for zi in c9["z"]]
    uv9_g = list(zip(c10["u"], c10["v"]))
    uv10 = [([2, 0], zi) for zi in c11["z"]]

    s8 = spec_max(uv8)
    s9_s1 = spec_max(uv9_s1)
    s9_g = spec_max(uv9_g)
    s10 = spec_max(uv10)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Dimension profile n = 2..10 comparing complex rank-2 witnesses, real balanced saturation, and circulant sup
    ns = np.array([2, 3, 4, 5, 6, 7, 8, 9, 10])
    circ_sup = [0.0 if n == 2 else (n - 1.0) ** (-1.0 / n) for n in ns]
    real_bal = [1.0 for _ in ns]
    complex_best = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.01956, 1.06660, 1.09508]
    cert_x = [8, 9, 10]
    cert_ray = [
        float(Fraction(c8["rayleigh_ratio"])),
        float(Fraction(c10["rayleigh_ratio"])),
        float(Fraction(c11["rayleigh_ratio"])),
    ]

    ax1.axhline(1.0, color="#333333", ls="--", lw=1.4, label=r"Bapat-Sunder bound $= 1$ (real balanced saturation)")
    ax1.plot(ns[1:], circ_sup[1:], "s--", color="#1f77b4", lw=1.7, ms=5.5,
             label=r"Circulant root supremum $(n-1)^{-1/n}$")
    ax1.plot(ns, complex_best, "o-", color="#d62728", lw=2.0, ms=6.2,
             label=r"Complex rank-2 $\lambda_{\max}(F_A|_{\mathbf{1}^\perp})/\mathrm{per}(A)$")
    ax1.scatter(cert_x, cert_ray, s=85, marker="*", color="#ff7f0e", edgecolor="black", lw=0.7, zorder=6,
                label=r"Zero-float $\mathbb{Z}[i]$ Rayleigh witnesses")

    ax1.annotate(r"First rank-2 break ($n=8$)", xy=(8, 1.0196), xytext=(4.2, 1.055),
                 arrowprops=dict(arrowstyle="->", color="#99000d", lw=1.2), fontsize=8.3, fontweight="bold", color="#99000d")
    ax1.annotate(r"$n=10$: $1.0856$ cert.", xy=(10, cert_ray[2]), xytext=(6.2, 1.086),
                 arrowprops=dict(arrowstyle="->", color="#b35900", lw=1.1), fontsize=8.1, color="#b35900", fontweight="bold")
    ax1.set_xlabel(r"Matrix dimension $n$")
    ax1.set_ylabel(r"Ratio $\lambda_{\max}(F_A|_{\mathbf{1}^\perp}) / \mathrm{per}(A)$")
    ax1.set_title(r"(a) Rank-2 Complex Threshold & Zero-Float Witnesses")
    ax1.set_xlim(1.7, 10.5)
    ax1.set_ylim(0.72, 1.12)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="center left", framealpha=0.94, fontsize=7.4)

    # Panel B: Bar comparison of Complex Witness vs Centered 1^perp vs Real-Part Stripped (Phase-Breaking Proof)
    c12 = json.loads((CERT_DIR / "cert12_centered_1perp_witnesses.json").read_text(encoding="utf-8"))
    c13 = json.loads((CERT_DIR / "cert13_phase_stripping_restoration.json").read_text(encoding="utf-8"))
    labels = [r"$n=8$ gen.", r"$n=9$ ($s=1$)", r"$n=9$ gen.", r"$n=10$ ($s=2$)"]
    ray_vals = [
        float(Fraction(c8["rayleigh_ratio"])),
        float(Fraction(c9["rayleigh_ratio"])),
        float(Fraction(c10["rayleigh_ratio"])),
        float(Fraction(c11["rayleigh_ratio"])),
    ]
    spec_vals = [s8, s9_s1, s9_g, s10]
    re_vals = [float(Fraction(row["ratio_real_part"])) for row in c13["cases"]]

    x = np.arange(len(labels))
    w_bar = 0.25
    ax2.bar(x - w_bar, spec_vals, width=w_bar, color="#99000d", edgecolor="black", lw=0.7, label=r"Spectral $\lambda_{\max}(F|_{\mathbf{1}^\perp})/\mathrm{per}$")
    ax2.bar(x, ray_vals, width=w_bar, color="#ff7f0e", edgecolor="black", lw=0.7, label=r"Exact $\mathbb{Z}[i]$ Rayleigh witness")
    ax2.bar(x + w_bar, re_vals, width=w_bar, color="#2ca02c", edgecolor="black", lw=0.7, label=r"Phase-stripped $\mathrm{Re}(u,v)$")
    ax2.axhline(1.0, color="black", ls="--", lw=1.3)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.5)
    ax2.set_ylabel(r"Normalized ratio to $\mathrm{per}(A)$")
    ax2.set_title(r"(b) Exact Witnesses vs. Phase-Stripping Restoration")
    ax2.set_ylim(0.0, 1.22)
    ax2.grid(axis="y", alpha=0.25)
    ax2.legend(loc="upper left", framealpha=0.94, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_rank2_dimension_threshold_and_witnesses.png", bbox_inches="tight")
    plt.close(fig)


def fig3_complex_phase_geometry_and_eigen_spectra() -> None:
    c8 = json.loads((CERT_DIR / "cert08_refutation_rank2_n8_exact.json").read_text(encoding="utf-8"))
    c9 = json.loads((CERT_DIR / "cert09_refutation_rank2_n9_s1_compact.json").read_text(encoding="utf-8"))
    c11 = json.loads((CERT_DIR / "cert11_refutation_rank2_n10_s2_high_margin.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Complex plane positions of z_9 (s=1) and z_10/2 (s=2) showing broken phase symmetry
    z9 = [complex(a[0], a[1]) for a in c9["z"]]
    z10 = [complex(a[0], a[1]) / 2.0 for a in c11["z"]]
    theta = np.linspace(0, 2 * np.pi, 200)
    ax1.plot(np.cos(theta), np.sin(theta), ":", color="#7f7f7f", lw=1.2, label="Unit circle $|z| = 1$")
    ax1.axhline(0, color="#cccccc", lw=0.8)
    ax1.axvline(0, color="#cccccc", lw=0.8)
    ax1.scatter([z.real for z in z9], [z.imag for z in z9], s=85, marker="o", color="#1f77b4",
                edgecolor="black", lw=0.8, zorder=5, label=r"$n = 9$ compact $z_9$ ($s = 1$)")
    ax1.scatter([z.real for z in z10], [z.imag for z in z10], s=75, marker="^", color="#d62728",
                edgecolor="black", lw=0.8, zorder=5, label=r"$n = 10$ witness $z_{10}/2$ ($s = 2$)")
    ax1.annotate("Double zero\n$z_4 = z_6 = 0$", xy=(0.0, 0.0), xytext=(0.45, -1.65),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.2), fontsize=8.2, color="#1f77b4", fontweight="bold")
    ax1.set_xlabel(r"Real part $\mathrm{Re}(z_j / s)$")
    ax1.set_ylabel(r"Imaginary part $\mathrm{Im}(z_j / s)$")
    ax1.set_title(r"(a) Broken Phase & Radial Symmetry of Rank-2 Witnesses")
    ax1.set_xlim(-2.5, 2.5)
    ax1.set_ylim(-2.5, 2.5)
    ax1.set_aspect("equal", adjustable="box")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", framealpha=0.94, fontsize=7.6)

    # Panel B: Full normalized spectrum of F_A|_{1^perp} / per(A) for n=8, n=9(s=1), n=10(s=2)
    uv8 = list(zip(c8["u"], c8["v"]))
    uv9 = [([1, 0], zi) for zi in c9["z"]]
    uv10 = [([2, 0], zi) for zi in c11["z"]]
    for label, uv, col, mk in [
        (r"$n=8$ witness ($\lambda_{\max}=1.0156$)", uv8, "#1f77b4", "o"),
        (r"$n=9$ $s=1$ ($\lambda_{\max}=1.0062$)", uv9, "#2ca02c", "s"),
        (r"$n=10$ $s=2$ ($\lambda_{\max}=1.0951$)", uv10, "#d62728", "^"),
    ]:
        p, F = rank2_esp_np(uv)
        H = helmert(len(uv))
        ev = np.sort(np.linalg.eigvalsh(H.T @ F @ H) / p)[::-1]
        ax2.plot(np.arange(1, len(ev) + 1), ev, marker=mk, lw=1.8, ms=6.0, color=col, label=label)

    ax2.axhline(1.0, color="black", ls="--", lw=1.3, label=r"Bapat-Sunder bound $= 1$")
    ax2.axhspan(1.0, 1.15, color="#fde0dd", alpha=0.4)
    ax2.text(5.3, 1.055, "Violation region\n($\\lambda > \\mathrm{per}(A)$)", fontsize=8.3, color="#99000d", fontweight="bold")
    ax2.set_xlabel(r"Eigenvalue rank $j$ on $\mathbf{1}^\perp$ (descending)")
    ax2.set_ylabel(r"Normalized eigenvalue $\lambda_j(F_A|_{\mathbf{1}^\perp}) / \mathrm{per}(A)$")
    ax2.set_title(r"(b) Complete $\mathbf{1}^\perp$ Spectra of Counterexample Matrices")
    ax2.set_xticks(range(1, 10))
    ax2.set_xlim(0.7, 9.3)
    ax2.set_ylim(-0.02, 1.15)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="center right", framealpha=0.94, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_complex_phase_geometry_and_eigen_spectra.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_circulant_spectrum_and_amgm_barrier()
    fig2_rank2_dimension_threshold_and_witnesses()
    fig3_complex_phase_geometry_and_eigen_spectra()
    print("GENERATED_3_FIGURES_PAPER127")
