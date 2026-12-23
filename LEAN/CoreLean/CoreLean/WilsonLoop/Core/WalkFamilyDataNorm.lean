import CoreLean.ULPG
import CoreLean.UnitInverseIV10
import CoreLean.WilsonLoop.Core.StepWalks
import CoreLean.WilsonLoop.Core.SummationNumbers
import CoreLean.WilsonLoop.Core.WalkTermFamilyProduct

/-!
# The norm `‖·‖₂` of an operator expanded by a family of walk terms from data to data

A family of walk terms from data to data with the constants `(B, 0, δ)` bounds the operator `X`
which it expands in the norm `‖μ‖₂² = Σ_c |μ(c)|²` of the data (`dataNorm₂`), if its terms read and
write the data on the bonds of one layer only.  This is the end of the proof of
`lem:unit-second-entry`(ii): the entries of `X` are at most `N_𝒟Be^{-δd(c₋, c'₋)}`, and the test of
Schur gives `‖X‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ)`.

The norm in which (W1) bounds the terms is a supremum over blocks, so the bound of the operator
norm on `LBond T → M_N(ℂ)` which upstream states with `lem:unit-second-entry`(ii)
(`WalkFamilies.USEBody`) is one for the supremum norm and does not give the bound here.

## Main statements

* `WalkTermFamily.IsFamily.norm_entry_le`: the entries of an operator expanded by a family from
  data to data (upstream's `WalkFamilies.partial_entry_le` for all indices).
* `WalkTermFamily.IsFamily.dataNorm₂_le`: its norm `‖·‖₂`, for a family on the bonds of one layer.
* `IsDataFamilyOn.dataNorm₂_le`: the case of the families of a step on a set `S` of bonds.

## References

* Core, `def:walk-expansion`, `lem:unit-form-walks`(ii), `lem:unit-second-entry`(ii),
  `lem:summation`.
-/

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

namespace WalkTermFamily.IsFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM}
  {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {F : DataFamily hD RW N}
  {Φ : Quad T N}
  {X : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}

/-- **The entries of an operator expanded by a family from data to data** with the constants
`(B, p, δ)` (Core, the proof of `lem:unit-form-walks`(ii)), at a quadruple admissible on the torus:
`‖X[c, c'] Z‖ ≤ N_𝒟 B a_{j(c)}^p e^{-δd(c₋, c'₋)} ‖Z‖`. -/
theorem norm_entry_le {B δ : ℝ} {p : ℤ} (h : F.IsFamily G (dataKind T) (dataKind T) 𝔔 B p δ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hsep : 27 * ((20 + 2 * RW) * T.L) ≤ T.R)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) (hX : F.IsExpansion Φ X) (c c' : LBond T)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖entry X c c' Z‖ ≤ countND RW * B *
      (vectorBlockSpacing T (cm c) ^ p * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖) := by
  have hΦ' : ∀ ι ∈ (Set.univ : Set F.Idx), WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ :=
    fun ι _ ↦ hΦ.mono (Set.subset_univ _)
  have hs := family_clm_summable_sub (L_le_RM hR) hδ h Φ Set.univ hΦ'
  have hXs : X = ∑' ι : (Set.univ : Set F.Idx), F.term ι.1 Φ := by
    ext1 f
    rw [clm_tsum_apply hs, tsum_univ (fun ι ↦ F.term ι Φ f)]
    exact (hX f).tsum_eq.symm
  rw [hXs]
  exact partial_entry_le hsep hδ hB h Set.univ Φ hΦ' c c' Z

/-- **The norm `‖·‖₂` of an operator expanded by a family on the bonds of one layer** (Core, the
end of the proof of `lem:unit-second-entry`(ii)): a family from data to data with the constants
`(B, 0, δ)`, whose terms read and write the data on a set `A` of bonds of the layer `n`, bounds the
operator `X` which it expands at a quadruple admissible on the torus by
`‖X μ‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ) ‖μ‖₂`, if `RM ≥ r₁(½, 2δ)`. -/
theorem dataNorm₂_le {B δ : ℝ} (h : F.IsFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hsep : 27 * ((20 + 2 * RW) * T.L) ≤ T.R)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {A : Set (LBond T)} {n : ℕ} (hA : ∀ c ∈ A, c.1.1 = n)
    (hc : F.IsCompressedBy (restrBonds A) (restrBonds A))
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) (hX : F.IsExpansion Φ X)
    (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ (X μ) ≤
      4 * √N * countND RW * B * summationC1 T.L (1 / 2) (2 * δ) * dataNorm₂ μ := by
  classical
  obtain ⟨hl, hr'⟩ := hX.comp_eq_of_isCompressedBy hc
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hc1 := summationC1_nonneg T.L (1 / 2) (2 * δ)
  set K := 4 * countND RW * B * summationC1 T.L (1 / 2) (2 * δ) with hK
  have hK0 : 0 ≤ K := by positivity
  set k : LBond T → LBond T → ℝ :=
    fun c c' ↦ countND RW * B * Real.exp (-(δ * T.dF (cm c) (cm c'))) with hk
  set A' := Finset.univ.filter (· ∈ A) with hA'
  have hmem : ∀ c, c ∈ A' ↔ c ∈ A := fun c ↦ by simp [hA']
  -- the row and column sums of the bounds of the entries
  have hrow : ∀ c ∈ A', ∑ c' ∈ A', k c c' ≤ K := by
    intro c hc
    have h := row_sum_dF A n hA (L_le_RM hR) (by positivity) hr c ((hmem c).1 hc)
    rw [mul_div_cancel_left₀ δ two_ne_zero] at h
    simp only [hk]
    rw [← Finset.mul_sum]
    calc _ ≤ countND RW * B * (4 * summationC1 T.L (1 / 2) (2 * δ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = K := by rw [hK]; ring
  have hcol : ∀ c' ∈ A', ∑ c ∈ A', k c c' ≤ K := by
    intro c' hc'
    simpa only [hk, T.dF_comm (cm c')] using hrow c' hc'
  -- the test of Schur on the data restricted to `A`
  have key := kernel_image_le A' A' (entry X) k (fun _ _ ↦ by positivity)
    (fun c _ c' _ Z ↦ by
      have := h.norm_entry_le hB hδ.le hsep hΦ hX c c' Z
      rwa [zpow_zero, one_mul, ← mul_assoc] at this) hrow hcol (restrBonds A μ)
  have hsupp : ∀ (ν : LBond T → Matrix (Fin N) (Fin N) ℂ), ∀ c ∉ A', restrBonds A ν c = 0 :=
    fun ν c hc ↦ by rw [restr_apply, ite_eq_right (mt (hmem c).2 hc)]
  have hXμ : ∀ c, X μ c = ∑ c' ∈ A', entry X c c' (restrBonds A μ c') := fun c ↦ by
    rw [← apply_eq_sum_entry_supp X _ _ (hsupp μ), ← ContinuousLinearMap.comp_apply, hr']
  simp only [← hXμ] at key
  have hout : ∑ c, hs2 (X μ c) = ∑ c ∈ A', hs2 (X μ c) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    rw [← hl, ContinuousLinearMap.comp_apply, hsupp _ c hc]
    simp [hs2, ntr]
  have hin : ∑ c ∈ A', hs2 (restrBonds A μ c) ≤ ∑ c, hs2 (μ c) :=
    (Finset.sum_le_sum fun c hc ↦ by rw [restr_apply, ite_eq_left ((hmem c).1 hc)]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ hs2_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨by have := dataNorm₂_nonneg μ; positivity, ?_⟩
  calc ∑ c, hs2 (X μ c) ≤ N * K ^ 2 * ∑ c, hs2 (μ c) := by
        rw [hout]
        exact key.trans (by gcongr)
    _ = √N ^ 2 * K ^ 2 * dataNorm₂ μ ^ 2 := by
        rw [dataNorm₂_sq, Real.sq_sqrt (Nat.cast_nonneg N)]
    _ = _ := by rw [hK]; ring

end WalkTermFamily.IsFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}

/-- **The norm `‖·‖₂` of an operator expanded by a family on the data on `S`** (Core, the end of
the proof of `lem:unit-second-entry`(ii)): `‖X μ‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ) ‖μ‖₂` for the constants
`(B, 0, δ)` of the family, at a quadruple admissible on the torus. -/
theorem IsDataFamilyOn.dataNorm₂_le {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)} {B δ : ℝ} {F : DataFamily hD RW N} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (hB : 0 ≤ B)
    (hδ : 0 < δ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R)
    (hr : summationR1 S.L (1 / 2) (2 * δ) ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R * S.L ^ mw : ℕ) : ℝ))
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    {X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)} (hX : F.IsExpansion Φ X)
    (μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ (X μ) ≤ 4 * √N * countND RW * B * summationC1 S.L (1 / 2) (2 * δ) * dataNorm₂ μ := by
  refine h.isFamily.dataNorm₂_le hB hδ hsep hr (A := sBondSet S n Sb) (n := n) ?_ ?_ hΦ hX μ
  · rintro c ⟨b, -, hb⟩
    exact congrArg Prod.fst hb.symm
  · have := h.isCompressedBy
    rwa [restrS_eq] at this

end CoreLean.WilsonLoop
