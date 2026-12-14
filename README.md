# A Radical Bound Below Three Fifths for Perfect Numbers

[![Verify Lean 4 Proofs](https://github.com/batchatco/opn-radical-threshold/actions/workflows/verify.yml/badge.svg)](https://github.com/batchatco/opn-radical-threshold/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25171201.svg)](https://doi.org/10.5281/zenodo.25171201)

**Author:** Bradley Arthur Taylor (ORCID: [0009-0006-5164-4676](https://orcid.org/0009-0006-5164-4676))  
**Manuscript (v1.0.0):** [Zenodo Preprint v1.0.0 (DOI: 10.5281/zenodo.25171202)](https://zenodo.org/records/25171202) · [All versions (Concept DOI: 10.5281/zenodo.25171201)](https://doi.org/10.5281/zenodo.25171201) · [local PDF](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))  
**Lean 4 Formalization:** [`lean/RadicalThreshold.lean`](lean/RadicalThreshold.lean) · [`lean/AxiomAudit.lean`](lean/AxiomAudit.lean) · [`lean/SHA256SUMS`](lean/SHA256SUMS)

## Main Theorem

**Unconditional theorem.** Every perfect number $N$ (even or odd) satisfies

$$\mathrm{rad}(N)^{122} \le 2^{100049} N^{73}, \qquad \frac{73}{122} = \frac{3}{5} - \frac{1}{610},$$

where $\mathrm{rad}(N) = \prod_{p \mid N} p$ is the product of the distinct prime divisors of $N$.

This improves the previous unconditional exponents in $\mathrm{rad}(N) \ll N^{\beta}$ and crosses the threshold $\beta = 3/5$:

| Reference | Unconditional exponent $\beta$ | Rounded to 5 decimal places |
| :--- | :--- | ---: |
| Luca & Pomerance (2010) | $17/26$ | $0.65385$ |
| Acquaah & Konyagin (2012) | $2/3$ | $0.66667$ |
| Klurman (2016, Prop. 2.1) | $9/14$ | $0.64286$ |
| **This work (2026)** | **$73/122$** | **$0.59836$** |

**Conditional corollary (Section 7, outside Lean).** Assuming the rational $abc$ conjecture, every fixed squarefree homogeneous binary quintic $f \in \mathbb{Z}[X,Y]$ takes perfect values at only finitely many coprime integer pairs $(a,b)$. For coprime inputs, this extends the argument of [Klurman (2016, Proposition 2.6)](https://doi.org/10.1142/S1793042116500378) from degree $6$ to degree $5$ (the printed statement of Proposition 2.6 omits the coprimality hypothesis required by Theorem 2.3). The theorem does not establish whether odd perfect numbers exist.

## Proof Overview

Even perfect numbers and odd perfect numbers with Euler exponent $\alpha > 1$ already satisfy $\mathrm{rad}(N)^2 < 8N$. In the remaining case let $P$ be the set of prime divisors of $N$ other than the Euler prime $q$. Then $N = q \prod_{p \in P} p^{e_p}$ with each $e_p \ge 2$ even. Setting $D = \prod_{p \in P} p^{3e_p - 5}$, the core estimate is

$$q^{49} < 2^{100049} D^{24}.$$

Since $24(3e - 5) \le 73e - 122$ for every even $e \ge 2$, multiplying by $q^{73} \prod_{p \in P} p^{122}$ yields $\mathrm{rad}(N)^{122} \le 2^{100049} N^{73}$.

The manuscript proves the bound up to an absolute constant via subsequential logarithmic limits, while the Lean 4 formalization carries explicit integer-logarithm rounding bounds at finite $N$ throughout.

## Formal Verification in Lean 4

The unconditional theorem `RadicalThreshold.radical_bound`:
```lean
theorem RadicalThreshold.radical_bound (N : ℕ) (h : N.Perfect) :
    UniqueFactorizationMonoid.radical N ^ 122 ≤ 2 ^ 100049 * N ^ 73
```
uses only Mathlib's `Nat.Perfect` and `UniqueFactorizationMonoid.radical` and is formally machine-checked in **Lean 4 (`v4.34.1`)** against a pinned Mathlib revision (`d13f23b723b8a846827a245b89c10fc7d3f11612`):

- **19 proof modules** in [`lean/`](lean/) (**310** source `lemma`/`theorem` statements, trimmed strictly to what `RadicalThreshold.radical_bound` uses):
  - Two foundational divisor-sum and cyclotomic-divisibility modules: `ComponentCore`, `SquareResidues`.
  - Seventeen radical-threshold modules: `RFWeight`, `RFQuadratic`, `RFLifts`, `RFTwin`, `RFChain`, `RFQuartic`, `RFCore`, `RFCut`, `RFBalance`, `RFPairs`, `RFRoot`, `RFMixed`, `RFTrace`, `RFDouble`, `RFTwo`, `RFRemaining`, `RadicalThreshold`.
- **Axiom audit ([`lean/AxiomAudit.lean`](lean/AxiomAudit.lean)):** Checks all **673 kernel declarations** across the 19 proof modules by defining module (including **596 theorem-kind constants**, which include compiler-generated proof terms and structure projections), rejects `unsafe` and `partial` declarations, enforces exact module and declaration counts, and rejects any axiom outside `[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`, `native_decide`, or custom axioms.
- **Kernel replay:** `leanchecker --verbose` replays all 19 proof modules with the Lean kernel.

## Reproduce Locally

### 1. Standalone Lean 4 Build, Axiom Audit, and Kernel Replay

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain in [`lean-toolchain`](lean-toolchain)):

```bash
# Fetch prebuilt Mathlib oleans for the imported modules (smaller disk footprint)
mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' lean/*.lean | sort -u)
lake exe cache get "${imports[@]}"

# Verify SHA-256 checksums, build all 19 modules, run AxiomAudit.lean, and replay with leanchecker
bash scripts/verify_lean.sh
```

*(If you already have a local prebuilt Mathlib `.lake/packages` directory for commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, you can run completely offline with `MATHLIB_PACKAGES_DIR=/path/to/.lake/packages bash scripts/verify_lean.sh`—relative paths are supported.)*

### 2. Rebuild the Manuscript PDF

```bash
# Via containerized TeX Live (podman)
make -C paper pdf
make -C paper clean

# Or with a local pdfLaTeX installation (with newpx fonts)
make -C paper local
make -C paper clean
```

## Citation

```bibtex
@misc{Taylor2026OPNRadicalThreshold,
  author       = {Taylor, Bradley Arthur},
  title        = {A radical bound below three fifths for perfect numbers},
  month        = dec,
  year         = 2026,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25171201},
  url          = {https://doi.org/10.5281/zenodo.25171201}
}
```

## Provenance and AI Disclosure

Bradley Arthur Taylor selected the research problem and threshold target, directed the investigation, reviewed the mathematical proofs, exposition, and literature citations, audited the Lean 4 formalization, and takes full responsibility for the mathematical correctness of this work. Large-language-model AI research and coding assistants were used extensively to explore proof strategies, organize the case analysis, formalize the Lean 4 modules, and assist in drafting and editing the manuscript. The unconditional main theorem `RadicalThreshold.radical_bound` is type-checked by the Lean 4 (`v4.34.1`) kernel across all 19 modules and verified by `leanchecker` and `AxiomAudit.lean`; the conditional quintic corollary in Section 7 is outside the Lean formalization.

## License

- **Code, Lean 4 formalization, and scripts:** MIT License — see [`LICENSE`](LICENSE).
- **Manuscript (`paper/main.tex`, `paper/main.pdf`):** Creative Commons Attribution 4.0 International (CC BY 4.0) — see [`LICENSE-PAPERS.md`](LICENSE-PAPERS.md).
