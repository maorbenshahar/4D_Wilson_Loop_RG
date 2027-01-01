module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.MovedFamilies
public import CoreLean.WilsonLoop.Proof.RegularFamilyLocalData
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalComparison

/-!
# The current defect at a real point of a regular family

## Main statements

* `IsLocalShift.second_pullForms_torusLiftT` identifies the current of the pull-back with
  the second entry of the three averages at the same configuration.
* `IsLocalShift.exists_current_defect_of_isRegularFamily` gives the correction forms on `X`,
  their five bounds and the current identity with the site factors of the family.

## Implementation notes

The local change of base reads the field and move only near the sites of `X`. Its comparison
supplies one triple of correction forms for both the identity and the estimates. The two
transposed torus lifts use the moved and original configurations respectively.

## References

Supplement `eq:pull-back`, `def:regular-families`, `lem:change-of-base`(iii),
`eq:regular-conditions`, `lem:regular-real-points`(iii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  WilsonLoop WilsonLoop.ChangeOfBase

variable {N : ℕ}

/-- In Supplement `eq:pull-back`, the three averaged forms with the torus lift at `U`
give the same second entry in the grid and sequence notation, at any coarse field `V`. -/
theorem second_pullForms_torusLiftT {A : SeqDom} (s : A.IsLocalShift)
    (U : Config N (SequenceAverages.N0 s.fine)) (F : BaseForms N s.fine)
    (V : Config N (SequenceAverages.N0 A)) :
    (s.pullForms U (s.torusLiftT U) F).second V =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) U ⟨F.K, F.ψ, F.p⟩).secondEntry
        (aC A) V := by
  have hp : s.torusLiftT U F.p =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) U ⟨F.K, F.ψ, F.p⟩).p := by
    rw [averageForms_p (h := hS A) (m := A.mT) (k := A.k) U ⟨F.K, F.ψ, F.p⟩]
    funext μ y
    obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
    exact s.torusLiftT_apply_cast U F.p μ z
  change Ds2 (aC A) V (firstQ2 U F.K) + D0 (aC A) V (firstQp U F.ψ) + s.torusLiftT U F.p = _
  rw [firstQ2_apply, firstQp_apply, hp]
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The current in Supplement `lem:regular-real-points`(iii)** under `eq:regular-conditions`.
At each real parameter in `[-2, 2]`, the current pulled back at the moved configuration
is the transform by the site factors of the original pull-back current plus a correction.
The correction has zero first form, has current in `𝔤ᶜ` on the bonds of `X`, and satisfies
the five bounds with factor `C α₁ (a₀/a_j)^{min(β,1-β)} α₀/4` at run B's exponent `β = β_d`.
The identity holds at all bonds starting in `X`. -/
theorem exists_current_defect_of_isRegularFamily (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ (h : ℕ) [NeZero h] (β t₀ : ℝ),
    β ∈ Set.Ioo (0 : ℝ) 1 → 0 < t₀ → ∃ c C : ℝ, c ∈ Set.Ioc (0 : ℝ) t₀ ∧ 4 ≤ C ∧
    ∀ {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] (_ : hS A = h)
      (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
      (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ αr : ℝ)
      (U : Config N (SequenceAverages.N0 s.fine)) (F : ℂ → BaseForms N s.fine) (t : ℝ),
      QB.βd = β → s.IsRegularFamily QA QB (s.torusLiftT U) j X α₀ α₁ αr U F →
      1 ≤ j → j ≤ A.k → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr →
      RegularConditions N A.L r c C α₁ αr → t ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ D : BaseForms N A, D.A = 0 ∧ DivergenceFormsOn A hG β X (s.twoRunAverage U) j
        (C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * α₀ / 4)
        (D.second (s.twoRunAverage U)) D.K D.ψ D.p ∧
      (∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC) ∧
      ∃ v : Site (SequenceAverages.N0 A) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        ∀ y ∈ fineSet A X, v y ∈ G.carrier ∧
          v y = RelativeAverage.siteFactor U (aC s.fine • (F t).A)
            ((MultiscaleAverages.firstGrid (hS A) A.mT A.k).centre y) (hS A) ∧ ∀ μ,
          (s.pullForms ((F t).cfg U) (s.torusLiftT ((F t).cfg U)) ((F t).atCfg U)).second
              (s.twoRunAverage ((F t).cfg U)) μ y =
            Ad (v y) (((s.pullForms U (s.torusLiftT U) (F t)).second (s.twoRunAverage U) +
              D.second (s.twoRunAverage U)) μ y) := by
  classical
  obtain ⟨r, hr, Hdata⟩ := exists_changeOfBase_data_of_isRegularFamily hGc
  refine ⟨r, hr, ?_⟩
  intro h _ β t₀ hβ ht₀
  obtain ⟨d, hd, Hmem⟩ := exists_averages_mem G hGc h
  obtain ⟨c, C, _, ⟨hc, hcd⟩, hC, -, Hbase⟩ :=
    exists_changeOfBase G hGc h hβ (lt_min ht₀ hd)
  obtain ⟨hct, hcd⟩ := le_min_iff.mp hcd
  refine ⟨c, C, ⟨hc, hct⟩, hC, ?_⟩
  intro A _ _ hh s QA QB j X α₀ α₁ αr U F t hβd hreg hj hjk h₀ h₁ hαr hR ht
  subst h
  -- Use every site of X as a centre for the local change of base.
  let Y := (fineSet A X).toFinset
  have hY : ∀ y ∈ Y, A.ef y ∈ X := fun y hy ↦
    show y ∈ fineSet A X from Set.mem_toFinset.mp hy
  obtain ⟨D, hjD, hS', hX, hρ, hγ, hF, -, hU, hA, -⟩ :=
    Hdata s Y t hreg hj hjk h₀ h₁ hαr hR ht hY β (.inl hβd.symm)
  rw [← hX] at hU hA
  have hsites : ∀ y ∈ fineSet A X, y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S := by
    rw [hS']
    exact fun _ hy ↦ Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hy)
  -- Both certificates and the current identity must refer to this same Δ.
  obtain ⟨hv, -, hcomp, -⟩ := Hbase D
  obtain ⟨Δ, hform, hsize, hcurrent⟩ :=
    D.comparison_of_local U (F t).A ⟨(F t).K, (F t).ψ, (F t).p⟩ hF hU hA hcomp
  refine ⟨{ A := 0, K := Δ.K, ψ := Δ.ψ, p := Δ.p }, rfl, ?_, ?_, ?_⟩
  · subst j
    exact Data.divergenceFormsOn_twoRunAverage_quarter hG hjk hU hsites hρ hγ hform hsize
  · rw [grid_spacing_zero_seq A] at hform
    exact Data.restrictForm_secondEntry_twoRunAverage_mem_lieC hG hU hsites
      (fun z hz ν ↦ (Hmem hc hcd D z hz ν).1) hform
  refine ⟨fun y ↦ D.v (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm), fun y hy ↦ ?_⟩
  have hz := hsites y hy
  have := neZero_hS s.fine
  have := neZero_mT s.fine
  have ha : ((ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 : ℂ) = aC s.fine :=
    grid_spacing_zero_seq s.fine
  refine ⟨(hv _ hz).1, ?_, fun μ ↦ ?_⟩
  · have he := ((D.local_firstAverages_eq U (F t).A hU hA).2 _ (D.mem_nbhd hz)).1
    rw [ha, ← firstGrid_centre_cast, Site.cast_cast_symm] at he
    exact he
  · have he := (hcurrent _ hz μ).1
    rw [ha, grid_spacing_zero_seq A] at he
    rw [second_pullForms_torusLiftT, second_pullForms_torusLiftT]
    let P := averageForms (h := hS A) (m := A.mT) (k := A.k) U
      ⟨(F t).K, (F t).ψ, (F t).p⟩
    have hadd := P.secondEntry_add Δ (aC A) (s.twoRunAverage U)
    -- At the fine spacing, the three components of `atCfg` are those of `atConfig`.
    refine he.trans ?_
    exact congrArg (fun J : Form1 N (SequenceAverages.N0 A) ↦
      Ad (D.v (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (J μ y)) hadd

end CoreLean.Lattices.SeqDom.IsLocalShift
