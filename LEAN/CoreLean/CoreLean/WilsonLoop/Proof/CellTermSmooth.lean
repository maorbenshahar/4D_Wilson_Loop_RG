module

public import CoreLean.WilsonLoop.Proof.RegularCellDomains

/-!
# The deep cell terms at the smooth pairs

The value of the term `T_□` of a cell of a layer `i(□) ≥ j + 2` is the near sum `Δ_*(□)` of Core
`lem:cell-smooth`, for every pair `(𝐔, 𝐉)`, where `𝐉` need not be the current of `𝐔`: the base
points of the cell lie in `Λ_j^{∼-1}`, its near domains lie in `Λ_j`, and `φ_j = 1` near it.

## Main statements

* `TermAction.termAt_cell_eq_nearCellSum`: the identity with the near sum.
* `exists_norm_termAt_cell_le`: `|T_□| ≤ C'_D(β') E₀ M⁸ (a_j / a_i)^(4 + β')`.

## References

Core `prop:lower-scale-chain` ("The cell terms"), `lem:cell-smooth`, `def:lower-cells` and the text
after it.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N}

/-- **A deep cell term is the near sum of `lem:cell-smooth`** (Core `prop:lower-scale-chain`, "The
cell terms"), at any argument at which the two readings of the regular terms agree. -/
theorem TermAction.termAt_cell_eq_nearCellSum {C : CubeSystem} {P : Type*} {n j : ℕ}
    {T : TermAction N C P} {D : DensityCouplings N C} {ℓ : Label C n} {hj : j ≤ C.k}
    {Q : (C.pi j hj).Idx} {a : ℂ} {hG : G.LieInput} {A : TermArgument N C.size P}
    (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hφ : ∀ x ∈ ℓ.innerΛ j hj, T.cutoff j x = 1)
    (hQ : j + 2 ≤ ℓ.cellLayer hj Q) (u : Site C.size → G.carrier)
    (he : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q), ∀ X ∈ ℓ.nearDomains hj Q z,
      ∀ hX : (C.pi j hj).unionSites X ⊆ ℓ.lowerCellCube hj Q,
        D.E j hj X
            (((A.pairOn (ℓ.lowerCellCube hj Q)).gauge fun x ↦ u x).interiorPart.restrict hX) z =
          D.E j hj X (A.pairOn _) z) :
    T.termAt D ℓ a hG (.cell j hj Q) A =
      (D.E j hj).nearCellSum (D.β j) Q (ℓ.cellReach hj Q) (A.pairOn (ℓ.lowerCellCube hj Q)) u := by
  refine Eq.trans (sum_congr rfl fun z hz ↦ ?_)
    (RegularFamily.sum_nearDomains_eq_nearCellSum hQ u he)
  have hz' : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj :=
    hs.mem_innerΛ_of_dinf_le hj₁ hQ (CubeSystem.dinf_centre_le_of_mem_pointsIn hz)
  have hw : T.cutoff j * (C.cells j hj).hat z = (C.cells j hj).hat z := by
    funext x
    by_cases hx : (C.cells j hj).hat z x = 0
    · rw [Pi.mul_apply, hx, mul_zero]
    · rw [Pi.mul_apply, hφ x (hs.mem_innerΛ_of_dinf_le hj₁ hQ
        (CubeSystem.dinf_centre_le_of_hat_ne_zero hz hx)), one_mul]
  rw [ite_eq_left hz', hw]
  simp only [PairOn.ofCurrent_one]
  rfl

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The bound of the deep cell terms** (Core `prop:lower-scale-chain`, "The cell terms"): a cell
of a layer `i ≥ j + 2` has `|T_□| ≤ C'_D(β') E₀ M⁸ (a_j / a_i)^(4 + β')` at every argument which
is smooth on `Q_*(□)` with the constants `(a_j / a_i, t, β')`, `M t ≤ c_D`, and lies in the domains
of the terms of the cell. The numbers are those of `lem:cell-smooth`. The scale is `j + 1`. -/
theorem exists_norm_termAt_cell_le (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (D : DensityCouplings N C) {E₀ : ℝ}, 0 ≤ E₀ →
        (D.E (j + 1) hj).IsRegular G
          (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
        c.IsCovariantFamily hj (D.E (j + 1) hj) →
      ∀ {ℓr : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) E₀ (D.β (j + 1)) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ {n : ℕ} {P : Type*} (ℓ : Label C n) (T : TermAction N C P), ℓ.Separated →
        ℓ.IsCutoff (j + 1) hj (T.cutoff (j + 1)) →
      ∀ (Q : (C.pi (j + 1) hj).Idx), j + 1 + 2 ≤ ℓ.cellLayer hj Q →
      ∀ (a : ℂ) (hG : G.LieInput) (𝔓 : (i : ℕ) → (hi : i ≤ C.k) → PairSets N (C.pi i hi))
        (A : TermArgument N C.size P),
        T.IsTermDefinedAt ℓ (fun i hi X ↦ pairSpace Pp i ((C.pi i hi).unionSites X) α₀ α₁ α₀) 𝔓
          (.cell (j + 1) hj Q) A →
        IsSmoothPair G (j + 1) βd ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - (j + 1)))⁻¹ t β'
          (A.pairOn (ℓ.lowerCellCube hj Q)) →
        ‖T.termAt D ℓ a hG (.cell (j + 1) hj Q) A‖ ≤ CD * E₀ * (C.M : ℝ) ^ 8 *
          ((C.L : ℝ) ^ (ℓ.cellLayer hj Q - (j + 1)))⁻¹ ^ (4 + β') := by
  obtain ⟨cD, hcD, H⟩ := exists_norm_nearCellSum_le hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  refine ⟨cD, hcD, fun β' hβ' ↦ ?_⟩
  obtain ⟨CD, H⟩ := H β' hβ'
  refine ⟨|CD|, abs_nonneg _, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj D E₀ hE₀ hE hcov ℓr hr hrT hβ t ht hmt n P ℓ T hs hφ Q hQ
    a hG 𝔓 A hA hpair
  have hm : 2 ≤ ℓ.cellLayer hj Q - (j + 1) := by omega
  have hmk : j + 1 + (ℓ.cellLayer hj Q - (j + 1)) ≤ C.k := by
    rw [Nat.add_sub_cancel' (by omega)]
    exact (ℓ.topLayer_le _).trans ℓ.ord_le
  have hmr : 32 * (C.M : ℝ) * C.L ^ (j + 1 + (ℓ.cellLayer hj Q - (j + 1))) ≤ ℓr := by
    refine le_trans ?_ hr
    have hL₁ : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    gcongr
  have hreach : ℓ.cellReach hj Q = C.L ^ (ℓ.cellLayer hj Q - (j + 1) - 1) / 8 := ite_eq_left hQ
  obtain ⟨u, B, F, hrep⟩ := hpair
  have H' := H C hCL hCM c hc Pp hPp hj _ hE hcov hr hrT hβ _ hm hmr t ht hmt Q
  rw [← hreach] at H'
  obtain ⟨hread, hnorm⟩ := H' (A.pairOn (ℓ.lowerCellCube hj Q)) u B F hrep
  rw [T.termAt_cell_eq_nearCellSum hs (Nat.succ_pos j) hφ.eq_one hQ u fun z hz X hX hX' ↦ ?_]
  · refine hnorm.trans ?_
    gcongr
    exact le_abs_self CD
  · obtain ⟨hconn, hzX, -, -⟩ := Label.mem_nearDomains.1 hX
    have hz' := hs.mem_innerΛ_of_dinf_le (Nat.succ_pos j) hQ
      (CubeSystem.dinf_centre_le_of_mem_pointsIn hz)
    exact (hread X (Cubes.mem_domains.2 hconn) hX').2 (hA z hz hz' X hX) z (mem_pointsIn.2 hzX)

end CoreLean.WilsonLoop

end
