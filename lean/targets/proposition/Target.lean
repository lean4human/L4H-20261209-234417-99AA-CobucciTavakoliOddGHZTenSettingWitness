import Mathlib

open Matrix
open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker

/-- A density state is a positive semidefinite complex matrix of trace one. -/
def CTOddGhz.DensityState (n : Type*) [Fintype n] [DecidableEq n] :=
  {rho : CStarMatrix n n ℂ // 0 ≤ rho ∧ Matrix.trace rho = 1}

/-- The phase used in the quadratic-phase bases. -/
noncomputable def CTOddGhz.windowRoot (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

/-- The outer product of a vector with its conjugate. -/
noncomputable def CTOddGhz.rankOneDensity {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

/-- The basis vector `|e_l^{(j)}⟩ = d^{-1/2} Σ_m ω^{m(l+jm)} |m⟩`. -/
noncomputable def CTOddGhz.basisVec (d j l : ℕ) : Fin d → ℂ :=
  fun m => (1 / Real.sqrt d : ℂ) * CTOddGhz.windowRoot d ^ ((m : ℕ) * (l + j * (m : ℕ)))
/-- The basis-index tuples `L`, Eq. (V1). -/
def CTOddGhz.tuples (d : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, d - 2), (d - 1, d - 1, 2), (0, 1, d - 1), (1, 0, d - 1),
    (0, d - 1, 1), (1, d - 1, 0), (d - 1, 0, 1), (d - 1, 1, 0)]
/-- The witness operator `𝒲_d`, Eq. (V2). -/
noncomputable def CTOddGhz.witness (d : ℕ) : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ :=
  (3 : ℂ) • ∑ l : Fin d,
      CTOddGhz.rankOneDensity (Pi.single l 1) ⊗ₖ (CTOddGhz.rankOneDensity (Pi.single l 1) ⊗ₖ CTOddGhz.rankOneDensity (Pi.single l 1)) +
    ((CTOddGhz.tuples d).map fun j =>
      ∑ l ∈ (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter
          (fun l => ((l.1 : ℕ) + (l.2.1 : ℕ) + (l.2.2 : ℕ)) % d = 0),
        CTOddGhz.rankOneDensity (CTOddGhz.basisVec d j.1 l.1) ⊗ₖ
          (CTOddGhz.rankOneDensity (CTOddGhz.basisVec d j.2.1 l.2.1) ⊗ₖ CTOddGhz.rankOneDensity (CTOddGhz.basisVec d j.2.2 l.2.2))).sum
/-- The GHZ vector `ghz_{3,d} = d^{-1/2} Σ_i |i⟩^{⊗3}`, Eq. (5). -/
noncomputable def CTOddGhz.ghz (d : ℕ) : Fin d × Fin d × Fin d → ℂ :=
  (1 / Real.sqrt d : ℂ) • ∑ i : Fin d, (Pi.single (i, i, i) 1 : Fin d × Fin d × Fin d → ℂ)
/-- Schmidt rank across the bipartition that separates party `k` from the other two. -/
noncomputable def CTOddGhz.cutRank {d : ℕ} (k : Fin 3) (ψ : Fin d × Fin d × Fin d → ℂ) : ℕ :=
  match k with
  | ⟨0, _⟩ => (Matrix.of fun (i : Fin d) (j : Fin d × Fin d) => ψ (i, j.1, j.2)).rank
  | ⟨1, _⟩ => (Matrix.of fun (i : Fin d) (j : Fin d × Fin d) => ψ (j.1, i, j.2)).rank
  | ⟨_, _⟩ => (Matrix.of fun (i : Fin d) (j : Fin d × Fin d) => ψ (j.1, j.2, i)).rank
/-- `σ` has Schmidt number at most `r` across bipartition `k`. -/
def CTOddGhz.SchmidtNumberLE {d : ℕ} (k : Fin 3) (r : ℕ)
    (σ : CTOddGhz.DensityState (Fin d × Fin d × Fin d)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Fin d × Fin d × Fin d → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
    (∀ i, CTOddGhz.cutRank k (ψ i) ≤ r) ∧
    CStarMatrix.ofMatrix.symm σ.1 = ∑ i, ((p i : ℝ) : ℂ) • Matrix.vecMulVec (ψ i) (star (ψ i))
/-- A decomposition `ρ = Σ_{S|S̄} q_{S|S̄} σ_{S|S̄}` with every `r_{S|S̄} ≤ r`, Eq. (2). -/
def CTOddGhz.GMEDecomposable {d : ℕ} (r : ℕ) (ρ : CTOddGhz.DensityState (Fin d × Fin d × Fin d)) : Prop :=
  ∃ (q : Fin 3 → ℝ) (σ : Fin 3 → CTOddGhz.DensityState (Fin d × Fin d × Fin d)),
    (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ (∀ k, CTOddGhz.SchmidtNumberLE k r (σ k)) ∧
    CStarMatrix.ofMatrix.symm ρ.1 = ∑ k, ((q k : ℝ) : ℂ) • CStarMatrix.ofMatrix.symm (σ k).1
/-- The GME-dimension `D_GME(ρ)`, Eq. (2). -/
noncomputable def CTOddGhz.gmeDim {d : ℕ} (ρ : CTOddGhz.DensityState (Fin d × Fin d × Fin d)) : ℕ :=
  sInf {r | CTOddGhz.GMEDecomposable r ρ}
/-- (V3) and (V4) for every odd local dimension. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, Odd d → ∀ ρ : CTOddGhz.DensityState (Fin d × Fin d × Fin d),
    (Matrix.trace (CTOddGhz.witness d * CStarMatrix.ofMatrix.symm ρ.1)).re ≤
      3 + 9 * (CTOddGhz.gmeDim ρ : ℝ) / d ∧
      (star (CTOddGhz.ghz d) ⬝ᵥ (CStarMatrix.ofMatrix.symm ρ.1 *ᵥ CTOddGhz.ghz d)).re ≥
        ((Matrix.trace (CTOddGhz.witness d * CStarMatrix.ofMatrix.symm ρ.1)).re - 3) / 9
