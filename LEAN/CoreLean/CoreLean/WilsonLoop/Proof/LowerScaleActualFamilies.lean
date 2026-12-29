module

public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.PairMoveFamilies
public import CoreLean.WilsonLoop.Proof.LowerScaleActualNumbers
public import CoreLean.WilsonLoop.Proof.LowerScaleReading

/-!
# The real moved reads of the second family

## Main statements

* `SecondMove.movedSecondRead` forms the holomorphic family at a real point
  of a derived family, from a single witness of (E4).
* `EvaluationRadii.LowerScaleNumbers.isSecondFineRead` verifies the numerical
  tests of the moved alternative with the common bound one.
* `TermArgument.isMovedCouplingRead_of_field` uses only (E3) for the coupling.

## Implementation notes

A real point of a derived family is itself a family by constant substitution.
This uses neither a choice of the forms elsewhere nor a continuation to the
complex pairs of the chain. The real logarithm uses the product estimate at
the fine spacing, for both factors together.

## References

Core `prop:lower-scale-chain` (c), `def:derived-terms`(i), `def:evaluation-pairs`,
`prop:finer-second-order`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open LatticePaths Blocks

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem}
  {X Y Z : Finset (Site C.size)} {i j : ℕ} {β t β' r d : ℝ}
  {U : Config N C.size} {q : PairOn N Y} {A B : Form1 N C.size}
  {F F₀ : SecondEntryForms N C.size} {u : Site C.size → G.carrier}
  {𝒜 : Set (PolydiscFamily (PairOn N X))} {𝔓 : Set (PairOn N X)}

/-- Reality at the interior bonds and the continuation by zero used for a
finer term in Core `def:derived-terms`. -/
theorem PairOn.IsReal.finerPair (hq : q.IsReal G) : IsRealPair G (q.finerPair C) := by
  constructor
  · intro μ x
    simp only [PairOn.finerPair, Config.cast_apply]
    exact hq.isGField_toConfig _ _
  · suffices ∀ μ x, q.interiorPart.toForm μ x ∈ G.lie by
      intro μ x
      simp only [PairOn.finerPair, Form1.cast_apply]
      exact this _ _
    intro μ x
    by_cases hb : (μ, x) ∈ bondsIn Y
    · exact (q.interiorPart.toForm_of_mem hb).symm ▸
        (show q.interiorPart.J ⟨(μ, x), hb⟩ ∈ G.lie by
          simp only [PairOn.interiorPart]
          split
          · exact (hq _).2
          · exact G.zero_mem_lie)
    · rw [PairOn.toForm_of_notMem _ hb]
      exact G.zero_mem_lie

/-- The second logarithm in Core `prop:lower-scale-chain` (c) is real on
the real slice. Use (S1) and (E3) to stay in the product chart. -/
theorem SecondMove.real_log
    (h : SecondMove (S := C.toScales) G U i β r d q B F)
    (hbase : IsSmoothPairRep j β (C.spacing j / C.spacing i) t β'
      (PairOn.ofCurrent (C.spacing 0) hG Y U) u A F₀) (hji : j ≤ i)
    (ht : t ≤ 1 / 512) (hr : r ≤ 1 / 512)
    (hA : ∀ b ∈ bondsIn Y, A b.1 b.2 ∈ G.lie) (hB : ∀ b ∈ bondsIn Y, B b.1 b.2 ∈ G.lie)
    (μ : Fin 4) (x : Site C.size) (hb : (μ, x) ∈ bondsIn Y) :
    movedForm (C.spacing 0) (AdF1 (fun y ↦ u y) B) A μ x ∈ G.lie := by
  refine movedForm_mem_lie hG (C.spacing_pos 0) (GaugeGroup.Ad_mem_lie (u x).2
    (hB _ hb)) (hA _ hb) ?_
  have ha := (mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le)
    (norm_nonneg _)).trans (hbase.norm_A_le _ hb)
  have hh := (div_le_one (C.spacing_pos i)).2 (C.spacing_monotone hji)
  have ht' := ha.trans ((mul_le_mul_of_nonneg_left ht
    (div_pos (C.spacing_pos j) (C.spacing_pos i)).le).trans
    (mul_le_of_le_one_left (by norm_num) hh))
  rw [AdF1, G.opNorm_Ad (u x).2]
  have hb' := (h.field.spacing_zero_mul_norm_le _ hb).trans hr
  change C.spacing 0 * ‖B μ x‖ ≤ 1 / 512 at hb'
  change C.spacing 0 * ‖A μ x‖ ≤ 1 / 512 at ht'
  linarith

/-- A real move with (E3)–(E4) at a point of the prescribed derived family
gives the witness read by Core `prop:finer-second-order` on the term domain.
The same point of the original family is used at every parameter. -/
theorem SecondMove.movedSecondRead
    (h : SecondMove (S := C.toScales) G U i β r d q B F)
    (hXZ : X ⊆ Z) (hZY : Z ⊆ Y) (hpath : IsGeodesicallyConvexAt Y (C.spacing i))
    (hU : ∀ b ∈ bondsIn Y, U b.1 b.2 ∈ G.carrier)
    (hbase : IsSmoothPairRep j β (C.spacing j / C.spacing i) t β'
      (PairOn.ofCurrent (C.spacing 0) hG Y U) u A F₀) (hji : j ≤ i)
    (ht : t ≤ 1 / 512) (hr : r ≤ 1 / 512)
    (hA : ∀ b ∈ bondsIn Y, A b.1 b.2 ∈ G.lie) (hB : ∀ b ∈ bondsIn Y, B b.1 b.2 ∈ G.lie)
    (hq : q.IsReal G) (hC : G.carrier ≤ G.complexified)
    {φ : PolydiscFamily (PairOn N X)} (hφ : φ ∈ 𝒜) (ha : φ.IsHolomorphic PairOn.toAmbient)
    (hD : Set.MapsTo φ.toFun φ.domain (𝔓 ∩ {p | p.MemComplexified G}))
    {v : Fin φ.dim → ℂ} (hv : v ∈ φ.domain)
    (he : φ.toFun v = (q.restrict (hXZ.trans hZY)).interiorPart) :
    Nonempty (MovedSecondRead hG C hXZ j i β t β' r d 𝒜 𝔓 (q.restrict (hXZ.trans hZY))) := by
  let M : SecondMoveFamily hG C Y j i β t β' r d 1 :=
    { Ω := Set.univ
      isOpen := isOpen_univ
      convex := convex_univ
      conj := fun _ _ ↦ Set.mem_univ _
      U := U
      real_base := hU
      u := u
      A := A
      F₀ := F₀
      base := hbase
      pair := fun _ ↦ q
      B := fun _ ↦ B
      F := fun _ ↦ F
      move := fun _ _ ↦ h }
  have hq' := hq.restrict (hXZ.trans hZY)
  refine ⟨{ Y := Y
            contains := hZY
            paths := hpath
            dim := 1
            family := M
            point := 0
            mem := Set.mem_univ _
            complex := fun b ↦ ⟨hC (hq' b).1, G.lie_subset_lieC (hq' b).2⟩
            agrees := .refl _
            analytic := ?_
            real_log := ?_
            real_pair := fun _ _ _ ↦ hq.finerPair
            along := ?_ }⟩
  · intro z _
    constructor <;> intros <;> simp only [SecondMoveFamily.coords, M] <;> exact analyticAt_const
  · intro z _ _ μ x
    suffices ∀ {k : ℕ} (e : C.size = k) (y : Site k) (D : SecondEntryForms N C.size),
        ((smoothQuint Y (movedForm (C.spacing 0) (AdF1 (fun y ↦ u y) B) A) D).cast e).B μ y ∈
          G.lie from this C.size_eq_N0 x _
    rintro _ rfl y D
    simp only [Quint.cast_rfl, smoothQuint]
    split_ifs with hb
    · exact h.real_log hbase hji ht hr hA hB μ y hb
    · exact G.zero_mem_lie
  · intro z _
    refine ⟨φ, hφ, ha, hD, fun _ ↦ v, analyticAt_const, hv, ?_⟩
    exact Eventually.of_forall fun _ ↦ he.trans
      (PairOn.fromFinerPair_finerPair (hXZ.trans hZY) q).symm

variable {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)} {m : ℕ}
  [NeZero N] {P : PairSpaceParams N C G} {V : SupportField G X} {p : PairOn N X}

/-- On a set contained in one layer, (E3) gives the field with the actual
radius ρ₁,ᵢ in the unit aᵢ. The bound applies also to the coupling terms. -/
theorem IsLayerPairRep.lowerField
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : i ≤ m) (hl : Y ⊆ layerOf Ω m X i) :
    IsFieldOfSize C.toScales (V.extend 1).toConfig Y i (R.ρ₁ i) B := by
  have hY := hl.trans (layerOf_subset _ _ _ _)
  have hr : (R.plusBounds P.β m).form i ≤ R.ρ₁ i :=
    mul_le_of_le_one_left (R.ρ₁_pos i).le
      (layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le _ _)
  constructor
  · exact fun b hb ↦ (h.form_le i hi b (bondsIn_mono hY hb) (hl (mem_bondsIn.1 hb).1)).trans hr
  · exact fun x μ ν hp ↦ (h.grad_le i hi x (hl (hp (mem_plaqCorners_self _ _ _)))
      μ ν (hp.trans hY)).trans hr

/-- Core `prop:lower-scale-chain` (c) on a box in one layer. The five
bounds of (E4) pass to the box with the denominator C_J intact. -/
theorem IsLayerPairRep.lowerSecondMove {c : Site C.size} {ρ : ℕ}
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) p V B F)
    (hi : i ≤ m) (hl : siteBox c ρ ⊆ layerOf Ω m X i) (hρ : 4 * ρ < C.size) :
    SecondMove (S := C.toScales) G (V.extend 1).toConfig i P.βd (R.ρ₁ i) (R.ρ₀ i / R.CJ)
      (p.restrict (hl.trans (layerOf_subset _ _ _ _))) B F := by
  have hY := hl.trans (layerOf_subset _ _ _ _)
  have hd : (R.plusBounds P.β m).size i ≤ R.ρ₀ i / R.CJ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (R.ρ₀_pos i).le
      (layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le _ _))
      (zero_le_one.trans R.one_le_CJ)
  refine { cfg := ?_
           mem := fun b hb ↦ h.form_mem b (bondsIn_mono hY hb)
           field := h.lowerField hi hl
           entry := h.forms.restrict hY
           size := (((h.size i hi).mono hY hl).mono_const hd).hasBaseSize hρ }
  intro b
  rw [PairOn.restrict_U, h.eq, expMul, SupportField.toConfig_extend_of_mem V (bondsIn_mono hY b.2)]

omit [NeZero N] in
/-- The moved alternative for the finer second family, with the common
bound one at every read of a given term. -/
theorem EvaluationRadii.LowerScaleNumbers.isSecondFineRead {ĝ : ℕ → ℝ}
    {cρ cD : ℝ} {hXZ : X ⊆ Z}
    (h : R.LowerScaleNumbers N C.L C.M ĝ cρ cD t)
    (hm : Nonempty (MovedSecondRead hG C hXZ j i β t β' (R.ρ₁ i) (R.ρ₀ i / R.CJ) 𝒜 𝔓 p)) :
    IsSecondFineRead hG C hXZ j i β ((C.L : ℝ) ^ (i - j))⁻¹ 1 𝒜 𝔓 p :=
  .inr ⟨t, ⟨h.small.1.le, by linarith [h.small.2]⟩, _, (R.ρ₁_pos i).le, h.product i,
    _, div_nonneg (R.ρ₀_pos i).le (zero_le_one.trans R.one_le_CJ), h.size i, _, hm⟩

/-- The extra test on the base in the moved coupling estimate holds
uniformly for any of the thresholds of `prop:lower-scale-chain`. -/
theorem eventually_lowerCouplingMove (N : ℕ) (a p : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), Real.sqrt N * (10 * couplingThreshold a p γ) ≤ 1 / 512 := by
  have h := ((tendsto_couplingThreshold a p).const_mul 10).const_mul (Real.sqrt N)
  rw [mul_zero, mul_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

/-- At the coupling terms only the configuration and (E3) enter. -/
theorem TermArgument.isMovedCouplingRead_of_field {Pe : Type*} {T : TermArgument N C.size Pe}
    (h : IsLayerPairRep C G P.βd P.Br Ω m (R.plusBounds P.β m) (T.pairOn X) V B F)
    (hi : i ≤ m) (hl : Y ⊆ layerOf Ω m X i)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512)) (hs : Real.sqrt N * (10 * t) ≤ 1 / 512)
    (hb : IsSmoothPair G j P.βd (C.spacing j / C.spacing i) t β'
      (PairOn.ofCurrent (C.spacing 0) hG Y (V.extend 1).toConfig)) :
    T.IsMovedCouplingRead (C := C) hG Y j i P.βd (R.ρ₁ i) β' := by
  refine ⟨t, ht, hs, _, B, fun b _ ↦ ((V.extend 1) b.1 b.2).2, hb, ?_, h.lowerField hi hl⟩
  intro b hby
  have hbX := bondsIn_mono (hl.trans (layerOf_subset _ _ _ _)) hby
  rw [expMul, SupportField.toConfig_extend_of_mem V hbX]
  exact h.eq ⟨b, hbX⟩

end CoreLean.WilsonLoop

end
