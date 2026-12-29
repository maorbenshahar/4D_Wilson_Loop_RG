module

public import CoreLean.WilsonLoop.Core.CellTermSum
public import CoreLean.WilsonLoop.Core.SecondFamilySum
public import CoreLean.WilsonLoop.Proof.CellTermSmooth
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.RegularCellCovariance

/-!
# The terms of the lower scales at the configurations of a chain — Core `prop:lower-scale-chain`

Core `eq:lower-scale-chain` bounds the sum of the norms of the terms of all the scales `j < n` whose
cells or base points lie in a cube `Δ` of `π_n` by `C_low ∑_{i ≤ n} #(Γ_i ∩ Δ)`, with a number
`C_low` which does not depend on `n`. The norm of a term is its supremum over the pairs at which
the chains read it.

## Main definitions

* `TermAction.termSup`: the norm `‖T‖` of a term, for given sets of arguments.
* `TermAction.IsLowerScaleBounded`: the terms are bounded, so that `termSup` bounds their values.
* `TermAction.LowerScaleReading`: what the estimate uses of the pairs read.

## Main statements

* `DensityCouplings.IsRegularUpTo.isCovariantFamily`: the covariance of the first families, from
  `def:regular-terms`(iv) at the shared data.
* `exists_lowerScale_sum_le`: the estimate for any numbers which bound the terms.
* `exists_lowerScaleChain_le`: Core `eq:lower-scale-chain` for sets of arguments with
  `LowerScaleReading`.

## Implementation notes

That the pairs of the chains are smooth and lie in the domains of the terms ("The smoothness of the
pairs" in the proof of the Core) is the hypothesis `LowerScaleReading`. For the terms of the second
family with `i ≥ j + 2` it contains the conclusion of `TrivTerm.finer_smooth_pair`.

## References

Core `prop:lower-scale-chain`, `eq:lower-scale-chain`, `def:lower-cells`, `lem:cell-smooth`,
`lem:finer-sum`, `def:regular-terms`, `def:derived-terms`.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid RetainedSmallField

/-- **Core `eq:lower-scale-chain` for any bounds of the terms**: `S j □` of the cell terms, with the
two hypotheses of "The cell terms" (`Label.CellTermBound`), and `T j z X`, `A j z` of the second
family and its counterterms (`Label.SecondFamilyBound`). The number `D` precedes the coupling, the
system, the order, the label and the cube. -/
theorem exists_lowerScale_sum_le (N L M : ℕ) {cg κ₀ Ec CJ cρ c B : ℝ} (hcg₀ : 0 < cg)
    (hκ₀ : 8 < κ₀) (hEc : 0 ≤ Ec) (hJ : 0 ≤ CJ) (hcρ : 0 < cρ) (hc : 0 < c) (hB : 0 ≤ B)
    {A₁ B₁ β' : ℝ} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hβ' : 0 < β') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ},
      P.IsAdmissible a ĝ → a.cg = cg → P.L = L → P.M = M → ĝ P.k ≤ 1 →
      ∀ {n : ℕ} (ℓ : Label P.toCubeSystem n) (Δ : (P.pi n ℓ.ord_le).Idx)
        (J : Finset (Fin n)) (κ : ℝ) (ρ βc : ℕ → ℝ)
        (S : (j : Fin n) → (P.pi j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ)
        (T : (j : Fin n) → (P.cells j (j.isLt.le.trans ℓ.ord_le)).Idx →
          Finset (P.pi j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ)
        (A : (j : Fin n) → (P.cells j (j.isLt.le.trans ℓ.ord_le)).Idx → ℝ),
      (∀ j ∈ J, ∀ Q ∈ (P.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((P.pi n ℓ.ord_le).sites Δ),
        ℓ.CellTermBound (j.isLt.le.trans ℓ.ord_le) A₁ B₁ β' Q (S j Q)) →
      kappaC + 4 ≤ κ → (∀ j ∈ J, cρ * ĝ j ≤ ρ j) →
      (∀ j ∈ J, |βc j| ≤ B * (Ec * ĝ j ^ (κ₀ - 4))) →
      (∀ j ∈ J, ∀ i ≤ n, ∀ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn
          (layerOf ℓ.Ω n ((P.pi n ℓ.ord_le).sites Δ) i),
        ℓ.SecondFamilyBound (j.isLt.le.trans ℓ.ord_le) z i κ (Ec * ĝ j ^ (κ₀ - 4))
          (finerWeight N P.L CJ (ρ j)) (5 * 2 ^ 9 * P.L * P.M) c (βc j) (T j z) (A j z)) →
      ∑ j ∈ J, (∑ Q ∈ (P.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((P.pi n ℓ.ord_le).sites Δ), S j Q +
        ∑ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((P.pi n ℓ.ord_le).sites Δ),
          ((∑ X ∈ ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z, T j z X) + A j z)) ≤
        D * ∑ i : Fin (n + 1), (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          ((P.pi n ℓ.ord_le).sites Δ) : ℝ) := by
  obtain ⟨D, hD, H⟩ := exists_secondFamily_sum_le N L M hcg₀ hκ₀ hEc hJ hcρ hc hB
  refine ⟨|cellTermConst L A₁ B₁ β'| * ((M : ℝ) ^ 4)⁻¹ + D, by positivity, ?_⟩
  intro a P ĝ ha hcg hL hM hγ n ℓ Δ J κ ρ βc S T A hS hκ hρ hβ hT
  rw [sum_add_distrib, add_mul]
  refine add_le_add ?_ (H ha hcg hL hM hγ ℓ Δ J κ ρ βc T A hκ hρ hβ hT)
  refine (Label.CellTermBound.sum_cells_le (isUnion_sites Δ) hA₁ hB₁ hβ' J hS).trans ?_
  rw [hL, hM]
  gcongr
  exact le_abs_self _

namespace TermAction

variable {N : ℕ} {C : CubeSystem} {P : Type*} {n : ℕ}

/-- **The norm `‖T‖` of a term** in Core `prop:lower-scale-chain`: the supremum of its absolute
value over the set `𝒜 i` of the arguments at which the term `i` is read, and `0` if it is empty. It
is `0` also if the values are not bounded, so that a bound of it is of use only with
`TermAction.IsLowerScaleBounded`. -/
def termSup (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n) {G : GaugeGroup N}
    (a : ℂ) (hG : G.LieInput) (𝒜 : TermIndex C → Set (TermArgument N C.size P))
    (i : TermIndex C) : ℝ :=
  ⨆ A : 𝒜 i, ‖T.termAt D ℓ a hG i A‖

section Sup

variable {T : TermAction N C P} {D : DensityCouplings N C} {ℓ : Label C n} {G : GaugeGroup N}
  {a : ℂ} {hG : G.LieInput} {𝒜 : TermIndex C → Set (TermArgument N C.size P)} {i : TermIndex C}

theorem termSup_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ A ∈ 𝒜 i, ‖T.termAt D ℓ a hG i A‖ ≤ r) :
    T.termSup D ℓ a hG 𝒜 i ≤ r :=
  Real.iSup_le (fun A ↦ h A A.2) hr

/-- If the term is bounded on the set, its norm is a bound of every value. -/
theorem norm_termAt_le_termSup (h : BddAbove (Set.range fun A : 𝒜 i ↦ ‖T.termAt D ℓ a hG i A‖))
    {A : TermArgument N C.size P} (hA : A ∈ 𝒜 i) :
    ‖T.termAt D ℓ a hG i A‖ ≤ T.termSup D ℓ a hG 𝒜 i :=
  le_ciSup h ⟨A, hA⟩

theorem bddAbove_of_le {r : ℝ} (h : ∀ A ∈ 𝒜 i, ‖T.termAt D ℓ a hG i A‖ ≤ r) :
    BddAbove (Set.range fun A : 𝒜 i ↦ ‖T.termAt D ℓ a hG i A‖) :=
  ⟨r, by rintro _ ⟨A, rfl⟩; exact h A A.2⟩

end Sup

/-- **The terms of the lower scales with a cell or a base point in `Δ` are bounded at the pairs
read**, so that `termSup` bounds their values (`norm_termAt_le_termSup`). -/
structure IsLowerScaleBounded (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n)
    {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    (𝒜 : TermIndex C → Set (TermArgument N C.size P)) (Δ : (C.pi n ℓ.ord_le).Idx) : Prop where
  /-- The cell terms. -/
  cell : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ Q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ),
      BddAbove (Set.range fun A : 𝒜 (.cell j hj Q) ↦ ‖T.termAt D ℓ a hG (.cell j hj Q) A‖)
  /-- The terms of the second family. -/
  second : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ), (C.cells j hj).centre z ∈
      ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
        BddAbove (Set.range fun A : 𝒜 (.second j hj z X) ↦
          ‖T.termAt D ℓ a hG (.second j hj z X) A‖)
  /-- The terms `-β^c_j A(φ_j h_z, ·)`. -/
  coupling : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ),
      BddAbove (Set.range fun A : 𝒜 (.coupling j hj z) ↦ ‖T.termAt D ℓ a hG (.coupling j hj z) A‖)

/-- **The pairs at which the terms of the lower scales with a cell or a base point in `Δ` are
read**: what the proof of Core `prop:lower-scale-chain` uses of them. The sets `𝔘` and `𝔓` are the
domains of the two families, and `t` is the number `t_*`. -/
structure LowerScaleReading (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n)
    (G : GaugeGroup N) (a : ℂ) (hG : G.LieInput) (𝒜 : TermIndex C → Set (TermArgument N C.size P))
    (Δ : (C.pi n ℓ.ord_le).Idx) (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))
    (βd t β' κ c : ℝ) (Ec Λ : ℕ → ℝ) : Prop where
  /-- The cell terms are read in the domains of their regular terms. -/
  cell_defined : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ Q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ), ∀ A ∈ 𝒜 (.cell j hj Q),
      T.IsTermDefinedAt ℓ 𝔘 𝔓 (.cell j hj Q) A
  /-- At a cell of a layer `i ≥ j + 2` the pairs are smooth on `Q_*(□)` with the constants
  `(a_j / a_i, t_*, β')`. -/
  cell_smooth : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ Q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ), j + 2 ≤ ℓ.cellLayer hj Q →
      ∀ A ∈ 𝒜 (.cell j hj Q), IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - j))⁻¹ t β'
        (A.pairOn (ℓ.lowerCellCube hj Q))
  /-- The condition (E1) at the other cells. -/
  cell_plaq : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ Q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ), ℓ.cellLayer hj Q < j + 2 →
      ∀ A ∈ 𝒜 (.cell j hj Q), ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
        T.HasSmallPlaquettesAt z (1 / 2) A
  /-- The terms of the second family are read in their domains. -/
  second_defined : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n →
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ), (C.cells j hj).centre z ∈
      ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z, ∀ A ∈ 𝒜 (.second j hj z X), A.pairOn _ ∈ 𝔓 j hj X
  /-- The second order of a term of the second family at a base point of a layer `i ≥ j + 2`: the
  conclusion of `TrivTerm.finer_smooth_pair` under its two conditions, with the size `δ` of the
  domain and `h = a_j / a_i`. The number `s` is `t_*`, or `t + ρ_{1,i}` at the pair `P`. -/
  second_fine : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → ∀ i ≤ n, j + 2 ≤ i →
    ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
      (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
        ∃ δ ∈ Set.Icc 0 (5 * 2 ^ 9 * C.L * C.M * (1 + (C.pi j hj).linSize X)),
        ∃ s ∈ Set.Icc (0 : ℝ) 1,
          δ * (((C.L : ℝ) ^ (i - j))⁻¹ * s) ≤ 1 / 2048 →
          Λ j * δ * (3 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * s + (((C.L : ℝ) ^ (i - j))⁻¹ * s) ^ 2) ≤
            1 / 4 →
          δ ≤ c * (C.L : ℝ) ^ (i - j) → ∀ A ∈ 𝒜 (.second j hj z X),
            ‖T.termAt D ℓ a hG (.second j hj z X) A‖ ≤
              32 * (Ec j * exp (-(κ * (C.pi j hj).linSize X))) *
                (Λ j * δ * 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * s) ^ 2
  /-- The condition (E1) near the base points of the layer `i`, in the unit `a_i`. -/
  coupling_plaq : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → ∀ i ≤ n,
    ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
      ∀ A ∈ 𝒜 (.coupling j hj z),
        T.HasSmallPlaquettesAt z (1 / 2 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2) A

namespace LowerScaleReading

variable {T : TermAction N C P} {D : DensityCouplings N C} {ℓ : Label C n} {G : GaugeGroup N}
  {a : ℂ} {hG : G.LieInput} {𝒜 : TermIndex C → Set (TermArgument N C.size P)}
  {Δ : (C.pi n ℓ.ord_le).Idx} {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
  {βd t β' κ c : ℝ} {Ec Λ : ℕ → ℝ}

/-- **The cell terms at the pairs read** have the bounds `Label.CellTermBound` (Core
`prop:lower-scale-chain`, "The cell terms"), given the bound `CD (a_j / a_i)^(4 + β')` of
`lem:cell-smooth` at the smooth pairs, which is `exists_norm_termAt_cell_le`; and
they are bounded there. -/
theorem cellTermBound_and_bddAbove [NeZero N]
    (H : T.LowerScaleReading D ℓ G a hG 𝒜 Δ 𝔘 𝔓 βd t β' κ c Ec Λ) {j : ℕ} {hj : j ≤ C.k}
    (hj₁ : 1 ≤ j) (hjn : j < n) (hs : ℓ.Separated) (hφ : ℓ.IsCutoff j hj (T.cutoff j))
    {E₀ Cβ CD : ℝ} (hκ : kappaC ≤ κ) (hE₀ : 0 ≤ E₀) (hCβ : 0 ≤ Cβ) (hCD : 0 ≤ CD)
    (hE : ∀ X ∈ Cubes.domains (C.pi j hj).num,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X), ∀ q ∈ 𝔘 j hj X,
        ‖D.E j hj X q z‖ ≤ E₀ * exp (-κ * (C.pi j hj).linSize X))
    (h₁ : ∀ X, PairOn.trivial ∈ 𝔘 j hj X) (hβ : |D.β j| ≤ Cβ * E₀) {Q : (C.pi j hj).Idx}
    (hdeep : j + 2 ≤ ℓ.cellLayer hj Q → ∀ A, T.IsTermDefinedAt ℓ 𝔘 𝔓 (.cell j hj Q) A →
      IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - j))⁻¹ t β'
        (A.pairOn (ℓ.lowerCellCube hj Q)) →
      ‖T.termAt D ℓ a hG (.cell j hj Q) A‖ ≤
        CD * ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - j))⁻¹ ^ (4 + β'))
    (hQ : Q ∈ (C.pi j hj).inner ((C.pi n ℓ.ord_le).sites Δ)) :
    ℓ.CellTermBound hj CD ((2 * PolymerGrid.D7 + 24 * Cβ) * E₀ * (C.M : ℝ) ^ 4) β' Q
      (T.termSup D ℓ a hG 𝒜 (.cell j hj Q)) ∧
    BddAbove (Set.range fun A : 𝒜 (.cell j hj Q) ↦ ‖T.termAt D ℓ a hG (.cell j hj Q) A‖) := by
  have hD7 := PolymerGrid.D7_pos
  have hd (hi : j + 2 ≤ ℓ.cellLayer hj Q) (A) (hA : A ∈ 𝒜 (.cell j hj Q)) :=
    hdeep hi A (H.cell_defined j hj hj₁ hjn Q hQ A hA) (H.cell_smooth j hj hj₁ hjn Q hQ hi A hA)
  have hc (hi : ℓ.cellLayer hj Q < j + 2) (A) (hA : A ∈ 𝒜 (.cell j hj Q)) :=
    norm_termAt_cell_le (a := a) (hG := hG) hκ hE₀ hE h₁ hβ
      (fun x ↦ (abs_of_nonneg (hφ.nonneg x)).trans_le (hφ.le_one x))
      (H.cell_defined j hj hj₁ hjn Q hQ A hA) (H.cell_plaq j hj hj₁ hjn Q hQ hi A hA)
  refine ⟨⟨fun hi ↦ termSup_le (by positivity) (hd hi), fun hi ↦ termSup_le (by positivity) (hc hi),
    fun hi ↦ termSup_le le_rfl fun A _ ↦
      (norm_eq_zero.2 (termAt_cell_eq_zero hs hjn.le hφ.eq_zero hi)).le⟩, ?_⟩
  rcases lt_or_ge (ℓ.cellLayer hj Q) (j + 2) with hi | hi
  · exact bddAbove_of_le (hc hi)
  · exact bddAbove_of_le (hd hi)

/-- The crude bound of a term of the second family at the pairs read, from the bound of
`def:derived-terms` (Core `prop:lower-scale-chain`, "The second family"). -/
theorem norm_termAt_second_le [NeZero N]
    (H : T.LowerScaleReading D ℓ G a hG 𝒜 Δ 𝔘 𝔓 βd t β' κ c Ec Λ) {j : ℕ} {hj : j ≤ C.k}
    (hj₁ : 1 ≤ j) (hjn : j < n)
    (hE : ∀ X ∈ Cubes.domains (C.pi j hj).num,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X), ∀ q ∈ 𝔓 j hj X,
        ‖D.Ec j hj X q z‖ ≤ Ec j * exp (-κ * (C.pi j hj).linSize X))
    (h₁ : ∀ X, PairOn.trivial ∈ 𝔓 j hj X) {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ))
    (h : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj) {X : Finset (C.pi j hj).Idx}
    (hX : X ∈ ℓ.baseDomains hj z) (A) (hA : A ∈ 𝒜 (.second j hj z X)) :
    ‖T.termAt D ℓ a hG (.second j hj z X) A‖ ≤
      2 * (Ec j * exp (-(κ * (C.pi j hj).linSize X))) := by
  obtain ⟨hXd, hzX, -⟩ := mem_filter.1 hX
  have hb (q) (hq : q ∈ 𝔓 j hj X) := hE X hXd z hzX q hq
  have h₁' : PairOn.ofCurrent a hG _ 1 ∈ 𝔓 j hj X := by
    rw [PairOn.ofCurrent_one]
    exact h₁ X
  refine (norm_sub_le _ _).trans ((add_le_add
    (hb _ (H.second_defined j hj hj₁ hjn z hz h X hX A hA)) (hb _ h₁')).trans_eq ?_)
  rw [neg_mul]
  ring

/-- The bound of a term `-β^c_j A(φ_j h_z, ·)` at the pairs read, for a base point in the layer `i`
(Core `prop:lower-scale-chain`, "The second family"). -/
theorem norm_termAt_coupling_le [NeZero N]
    (H : T.LowerScaleReading D ℓ G a hG 𝒜 Δ 𝔘 𝔓 βd t β' κ c Ec Λ) {j : ℕ} {hj : j ≤ C.k}
    (hj₁ : 1 ≤ j) (hjn : j < n) (hφ : ∀ x, |T.cutoff j x| ≤ 1) {i : ℕ} (hi : i ≤ n)
    {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i))
    (A) (hA : A ∈ 𝒜 (.coupling j hj z)) :
    ‖T.termAt D ℓ a hG (.coupling j hj z) A‖ ≤
      96 * 5120 ^ 2 * |D.βc j| * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 4 := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hh : ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hw : ‖weightedAction (T.cutoff j * (C.cells j hj).hat z) A.config‖ ≤
      96 * (1 / 2 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2) ^ 2 :=
    norm_weightedAction_mul_hat_le hφ (by linarith) (H.coupling_plaq j hj hj₁ hjn i hi z hz A hA)
  simp only [termAt, DensityCouplings.couplingCoeff, ite_eq_left hjn, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
  have := mul_nonneg (abs_nonneg (D.βc j)) (pow_nonneg (sq_nonneg ((C.L : ℝ) ^ (i - j))⁻¹) 2)
  nlinarith

open Classical in
/-- **The terms of the second family and their counterterms at the pairs read** have the bounds
`Label.SecondFamilyBound` (Core `prop:lower-scale-chain`, "The second family"). The terms of the
second family have their base points in `Λ_j^{∼-1}`. -/
theorem secondFamilyBound [NeZero N]
    (H : T.LowerScaleReading D ℓ G a hG 𝒜 Δ 𝔘 𝔓 βd t β' κ c Ec Λ) {j : ℕ} {hj : j ≤ C.k}
    (hj₁ : 1 ≤ j) (hjn : j < n) (hE₀ : 0 ≤ Ec j)
    (hE : ∀ X ∈ Cubes.domains (C.pi j hj).num,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X), ∀ q ∈ 𝔓 j hj X,
        ‖D.Ec j hj X q z‖ ≤ Ec j * exp (-κ * (C.pi j hj).linSize X))
    (h₁ : ∀ X, PairOn.trivial ∈ 𝔓 j hj X) (hφ : ∀ x, |T.cutoff j x| ≤ 1) {i : ℕ} (hi : i ≤ n)
    {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i)) :
    ℓ.SecondFamilyBound hj z i κ (Ec j) (Λ j) (5 * 2 ^ 9 * C.L * C.M) c (D.βc j)
      (fun X ↦ if (C.cells j hj).centre z ∈ ℓ.innerΛ j hj then
        T.termSup D ℓ a hG 𝒜 (.second j hj z X) else 0)
      (T.termSup D ℓ a hG 𝒜 (.coupling j hj z)) := by
  have hzΔ : z ∈ (C.cells j hj).pointsIn ((C.pi n ℓ.ord_le).sites Δ) :=
    mem_pointsIn.2 (layerOf_subset _ _ _ _ (mem_pointsIn.1 hz))
  refine ⟨fun X hX ↦ ?_, fun hji X hX ↦ ?_,
    termSup_le (by positivity) (H.norm_termAt_coupling_le hj₁ hjn hφ hi hz)⟩
  · split_ifs with h
    · exact termSup_le (by positivity) (H.norm_termAt_second_le hj₁ hjn hE h₁ hzΔ h hX)
    · positivity
  · by_cases h : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj
    · obtain ⟨δ, hδ, s, hs, hf⟩ := H.second_fine j hj hj₁ hjn i hi hji z hz h X hX
      refine ⟨δ, hδ, s, hs, fun h₂ h₃ h₄ ↦ ?_⟩
      rw [ite_eq_left h]
      exact termSup_le (by positivity) (hf h₂ h₃ h₄)
    · refine ⟨0, ⟨le_rfl, by have := (C.pi j hj).linSize_nonneg X; positivity⟩, 0,
        ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ ?_⟩
      rw [ite_eq_right h]
      positivity

end LowerScaleReading

end TermAction

/-- **The first families of the shared data are covariant** in the sense of `lem:cell-energy` (Core
`def:regular-terms`(iv), a condition of `def:density`), for the numbers of the construction; see
`RegularFamily.SumCovariant.isCovariantFamily`. -/
theorem DensityCouplings.IsRegularUpTo.isCovariantFamily {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {C : CubeSystem} {ĝ : ℕ → ℝ}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {βd Br : ℝ} {mc n j : ℕ}
    {K : DensityConstructionConstants} {c : DensityConstants C G} {Pp : PairSpaceParams N C G}
    {derivedOver relicFamilies} {D : DensityCouplings N C}
    (hD : D.IsRegularUpTo c (DensitySpaces.core Pp ĝ derivedOver relicFamilies) n)
    (hCL : C.L = L) (hL : 28 ≤ L) (hP₀ : P₀.Good) (hβd : βd ≤ P₀.βb)
    (hc : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (hcK : c.IsConstructionConstants K ĝ) (hPp : Pp.HasNumbers P₀ βd Br mc) (hj : j + 1 ≤ C.k)
    (hjn : j + 1 ≤ n) : c.IsCovariantFamily hj (D.E (j + 1) hj) := by
  subst hCL
  exact (hD.regular_sum (j + 1) hj j.succ_pos hjn).isCovariantFamily hP₀ hPp.sameNumbers
    (hPp.βd_eq.trans_le hβd) hL hc (hcK.ᾱ₀_eq ▸ K.terms.ᾱ₀_pos) (hcK.ᾱ₁_eq ▸ K.terms.ᾱ₁_pos)
    (hD.regular (j + 1) hj j.succ_pos hjn)

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

open Classical in
/-- **Core `eq:lower-scale-chain`**: at the pairs with `TermAction.LowerScaleReading`, for a cube
`Δ` of `π_n`,
`∑_{j<n} (∑_{□ ⊂ Δ} ‖T_□‖ + ∑_T ‖T‖) ≤ C_low ∑_{i ≤ n} #(Γ_i ∩ Δ)`,
the sums over the cells of `π_j` in `Δ` and over the terms of the second family and of
`-β^c_j A(φ_j h_z, ·)` with their base points in `Δ`. The scales are `1 ≤ j < n`, those of the terms
of an effective action (`TermAction.scaleTerms`). The number `C_low` depends on the constants of the
construction only: it precedes the couplings, the system, the order, the label and the cube. The
number `t` is `t_*`, with `M t_* ≤ c_D` for `γ` small. The first part of
the conclusion says that the norms are bounds of the values. -/
theorem exists_lowerScaleChain_le (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) {cg CJ cρ cδ Cβc : ℝ} (hcg : 0 < cg) (hJ : 0 ≤ CJ)
    (hcρ : 0 < cρ) (hcδ : 0 < cδ) (hCβc : 0 ≤ Cβc) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ Clow : ℝ, 0 ≤ Clow ∧
      ∀ {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ},
      P.IsAdmissible a ĝ → a.cg = cg → P.L = L → P.eM = eM → ĝ P.k ≤ 1 →
      ∀ c : DensityConstants P.toCubeSystem G, c.minimiser.IsMinimalOrbit c.hr c.hG →
        c.IsConstructionConstants K ĝ →
      ∀ (Pp : PairSpaceParams N P.toCubeSystem G) derivedOver relicFamilies,
        Pp.HasNumbers P₀ βd Br mc → (∀ j hj X, PairOn.trivial ∈ overPairs (derivedOver j hj) X) →
      ∀ {n : ℕ} (D : DensityCouplings N P.toCubeSystem),
        D.IsRegularUpTo c (DensitySpaces.core Pp ĝ derivedOver relicFamilies) n →
      ∀ {ℓr : ℝ}, 32 * (P.M : ℝ) * P.L ^ P.k ≤ ℓr → ℓr ≤ P.size →
        D.HasReferenceCoefficients c K.refCoeff ℓr n →
        (∀ j, 1 ≤ j → j < n → |D.βc j| ≤ Cβc * c.Ec j) →
      ∀ {Pe : Type*} (T : TermAction N P.toCubeSystem Pe) (ℓ : Label P.toCubeSystem n),
        ℓ.Separated → ℓ.AreCutoffs T.cutoff →
      ∀ (Δ : (P.pi n ℓ.ord_le).Idx) (α : ℂ) (hG : G.LieInput)
        (𝒜 : TermIndex P.toCubeSystem → Set (TermArgument N P.size Pe)) (ρ : ℕ → ℝ),
        (∀ j, 1 ≤ j → j < n → cρ * ĝ j ≤ ρ j) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (P.M : ℝ) * t ≤ cD →
        T.LowerScaleReading D ℓ G α hG 𝒜 Δ
          ((DensitySpaces.core Pp ĝ derivedOver relicFamilies).regularPairs c)
          (DensitySpaces.core Pp ĝ derivedOver relicFamilies).derived
          βd t β' K.κ cδ c.Ec (fun j ↦ finerWeight N P.L CJ (ρ j)) →
        T.IsLowerScaleBounded D ℓ α hG 𝒜 Δ ∧
        ∑ j ∈ univ.filter fun j : Fin n ↦ 1 ≤ (j : ℕ),
          (∑ Q ∈ (P.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((P.pi n ℓ.ord_le).sites Δ),
              T.termSup D ℓ α hG 𝒜 (.cell j (j.isLt.le.trans ℓ.ord_le) Q) +
            ∑ z ∈ (P.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((P.pi n ℓ.ord_le).sites Δ),
              ((∑ X ∈ ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z,
                if (P.cells j (j.isLt.le.trans ℓ.ord_le)).centre z ∈
                    ℓ.innerΛ j (j.isLt.le.trans ℓ.ord_le) then
                  T.termSup D ℓ α hG 𝒜 (.second j (j.isLt.le.trans ℓ.ord_le) z X) else 0) +
                T.termSup D ℓ α hG 𝒜 (.coupling j (j.isLt.le.trans ℓ.ord_le) z))) ≤
          Clow * ∑ i : Fin (n + 1),
            (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
              ((P.pi n ℓ.ord_le).sites Δ) : ℝ) := by
  have hα₀ := K.terms.ᾱ₀_pos
  have hα₁ := K.terms.ᾱ₁_pos
  have hE₀ := K.terms.E₀_pos
  have hκc : kappaC + 4 ≤ K.κ := by
    refine le_trans ?_ hκ
    unfold kappaC polarisationKappa
    linarith
  obtain ⟨cD, hcD, H⟩ := exists_norm_termAt_cell_le hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ
    K.refCoeff
  obtain ⟨Cβ, hCβ, Hβ⟩ :=
    DensityConstants.exists_norm_familyCoeff_le (by omega : 28 ≤ L) hP₀ eM hα₀ hα₁
  refine ⟨cD, hcD, fun β' hβ' ↦ ?_⟩
  obtain ⟨CD, hCD, H⟩ := H β' hβ'
  have hD7 := PolymerGrid.D7_pos
  obtain ⟨Clow, hClow, Hlow⟩ := exists_lowerScale_sum_le N L (L ^ eM) hcg K.terms.eight_lt_κ₀
    K.terms.Ec₀_pos.le hJ hcρ hcδ hCβc
    (A₁ := CD * K.terms.E₀ * ((L ^ eM : ℕ) : ℝ) ^ 8)
    (B₁ := (2 * PolymerGrid.D7 + 24 * (Cβ + |K.refCoeff|)) * K.terms.E₀ * ((L ^ eM : ℕ) : ℝ) ^ 4)
    (by positivity) (by positivity) hβ'.1
  refine ⟨Clow, hClow, ?_⟩
  intro a P ĝ ha hcga hPL hPM hγ c hc hcK Pp derivedOver relicFamilies hPp htriv n D hD
    ℓr hr hrT hDβ hβc Pe T ℓ hs hφ Δ α hG 𝒜 ρ hρ t ht hMt hread
  have hM : P.M = L ^ eM := by rw [CubeSystem.M, hPL, hPM]
  have hEc (j : ℕ) (hj : j ≤ P.k) : c.Ec j = K.terms.Ec₀ * ĝ j ^ (K.terms.κ₀ - 4) := hcK.Ec_eq j hj
  have habs (j : ℕ) (hj : j ≤ P.k) (hj₁ : 1 ≤ j) (hjn : j < n) (x) : |T.cutoff j x| ≤ 1 := by
    have h := hφ j hj hj₁ hjn.le
    rw [abs_of_nonneg (h.nonneg x)]
    exact h.le_one x
  have hU : (DensitySpaces.core Pp ĝ derivedOver relicFamilies).regularPairs c =
      fun i hi X ↦ pairSpace Pp i ((P.pi i hi).unionSites X) K.terms.ᾱ₀ K.terms.ᾱ₁ K.terms.ᾱ₀ := by
    rw [← hcK.ᾱ₀_eq, ← hcK.ᾱ₁_eq]
    rfl
  rw [hU] at hread
  have hcell (j : ℕ) (hj : j ≤ P.k) (hj₁ : 1 ≤ j) (hjn : j < n) (Q)
      (hQ : Q ∈ (P.pi j hj).inner ((P.pi n ℓ.ord_le).sites Δ)) :
      ℓ.CellTermBound hj (CD * K.terms.E₀ * (P.M : ℝ) ^ 8)
        ((2 * PolymerGrid.D7 + 24 * (Cβ + |K.refCoeff|)) * K.terms.E₀ * (P.M : ℝ) ^ 4) β' Q
        (T.termSup D ℓ α hG 𝒜 (.cell j hj Q)) ∧
      BddAbove (Set.range fun A : 𝒜 (.cell j hj Q) ↦
        ‖T.termAt D ℓ α hG (.cell j hj Q) A‖) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
    have hreg : (D.E (m + 1) hj).IsRegular G (fun X ↦ pairSpace Pp (m + 1)
        ((P.pi (m + 1) hj).unionSites X) K.terms.ᾱ₀ K.terms.ᾱ₁ K.terms.ᾱ₀) K.terms.E₀ K.κ := by
      rw [← hcK.ᾱ₀_eq, ← hcK.ᾱ₁_eq, ← hcK.E₀_eq, ← hcK.κ_eq]
      exact hD.regular (m + 1) hj hj₁ hjn.le
    have hbeta := hDβ.β_le m hj hjn.le
    rw [hcK.E₀_eq] at hbeta
    have hβ := hbeta.abs_le (le_trans (by positivity) hr) hE₀.le
      (Hβ P.toCubeSystem hPL hPM c hc Pp hPp.sameNumbers (hPp.βd_eq ▸ hβd) hj _
        (le_polarisationKappa.trans hκ) hreg)
    exact hread.cellTermBound_and_bddAbove hj₁ hjn hs (hφ _ hj hj₁ hjn.le) (Cβ := Cβ + |K.refCoeff|)
      (by linarith) hE₀.le (by positivity) (by positivity)
      hreg.norm_le (fun X ↦ PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le) hβ
      (fun hi A hA hA' ↦ H P.toCubeSystem hPL hPM c hc Pp hPp hj D hE₀.le hreg
        (hD.isCovariantFamily hPL (by omega) hP₀ hβd hc hcK hPp hj hjn.le)
        hr hrT hbeta t ht hMt ℓ T hs (hφ _ hj hj₁ hjn.le) Q hi α hG
        (DensitySpaces.core Pp ĝ derivedOver relicFamilies).derived A hA hA')
      hQ
  have hEc₀ (j : ℕ) (hj : j ≤ P.k) : 0 ≤ c.Ec j := by
    rw [hEc j hj]
    exact K.terms.Ec_nonneg (ha.ref_pos hj).le
  have hregC (j : ℕ) (hj : j ≤ P.k) (hj₁ : 1 ≤ j) (hjn : j < n) :=
    (hD.regularC j hj hj₁ hjn.le).norm_le
  rw [hcK.κ_eq] at hregC
  refine ⟨⟨fun j hj hj₁ hjn Q hQ ↦ (hcell j hj hj₁ hjn Q hQ).2, fun j hj hj₁ hjn z hz h X hX ↦
    TermAction.bddAbove_of_le (hread.norm_termAt_second_le hj₁ hjn (hregC j hj hj₁ hjn)
      (htriv j hj) hz h hX), fun j hj hj₁ hjn z hz ↦ ?_⟩, ?_⟩
  · obtain ⟨i, -, hi, hzi⟩ := exists_mem_layerOf (Ω := ℓ.Ω) (Nat.zero_le n)
      (mem_pointsIn.1 hz) (ℓ.Ω_zero.symm ▸ mem_univ _)
    exact TermAction.bddAbove_of_le (hread.norm_termAt_coupling_le hj₁ hjn (habs j hj hj₁ hjn) hi
      (mem_pointsIn.2 hzi))
  rw [hM] at hcell
  refine Hlow ha hcga hPL hM hγ ℓ Δ _ K.κ ρ D.βc _ _ _ (fun j hj Q hQ ↦ ?_) hκc
    (fun j hj ↦ hρ j (mem_filter.1 hj).2 j.isLt) (fun j hj ↦ ?_) fun j hj i hi z hz ↦ ?_
  · exact (hcell j (j.isLt.le.trans ℓ.ord_le) (mem_filter.1 hj).2 j.isLt Q hQ).1
  · rw [← hEc j (j.isLt.le.trans ℓ.ord_le)]
    exact hβc j (mem_filter.1 hj).2 j.isLt
  · have hj₁ := (mem_filter.1 hj).2
    have hjk := j.isLt.le.trans ℓ.ord_le
    rw [← hEc j hjk]
    exact hread.secondFamilyBound hj₁ j.isLt (hEc₀ j hjk) (hregC j hjk hj₁ j.isLt) (htriv j hjk)
      (habs j hjk hj₁ j.isLt) hi hz

end CoreLean.WilsonLoop

end
