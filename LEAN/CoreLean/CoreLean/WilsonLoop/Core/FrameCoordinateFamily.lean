module

public import CoreLean.WilsonLoop.Core.MarginRepresentative
public import CoreLean.WilsonLoop.Core.LowerScaleActualCoordinates
public import CoreLean.WilsonLoop.Core.SecondFamilyTerm
public import CoreLean.WilsonLoop.Core.StepClass
public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Core.FinerBackground

/-!
# The families of the coordinates in the classes of the densities of a run

Core `lem:trivial-coordinates`(i), `cor:sets-second-family` and `def:derived-terms`(i): the pairs of
the quintuples in the open unit ball of `𝒩_Z` form, over the gauge field `1`, holomorphic families
in the sets of the second family of a density.  This is the hypothesis `IsTrivialCoordinateFamily`
under which the terms of the lower scales are `TrivTerm`s, in the proof of
`prop:lower-scale-chain`.

## Main statements

* `semZ_mono`: the number `𝒩_Z` is monotone in `Z`.
* `PairOn.InFamilyAt.of_eventually`: a map of pairs which is analytic near a point, with values in
  a class over one gauge field, is given by a family of the class there.
* `StepRadii.IsValid.trivWeights_le_finerWeight`: the weights of the coordinates are within the
  bound which the terms of the lower scales use.
* `StepFrame.CoordinateNumbers`: the conditions on the numbers of a frame.
* `exists_isTrivialCoordinateFamily`: the classes of a frame contain the families of the
  coordinates.

## References

Core `def:trivial-coordinates`, `lem:trivial-coordinates`, `cor:sets-second-family`,
`def:derived-terms`, `prop:lower-scale-chain`.
-/

@[expose] public section

open Set Filter

open scoped Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational
  PairConcrete LatticePaths RetainedSmallField SequenceIndex WalkFamilies

variable {N : ℕ}

section Mono

variable {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-- The largest of the numbers `w_t‖L_tP‖` is monotone in the weights. -/
theorem supSem_mono {E T : Type*} [AddCommGroup E] [Module ℂ E] [Fintype T] {w w' : T → ℝ≥0}
    (h : ∀ t, w t ≤ w' t) (L : T → E →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    supSem w L ≤ supSem w' L := fun P ↦
  (supSem_le_iff (apply_nonneg _ P)).2 fun t ↦
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (h t)) (norm_nonneg _)).trans
      ((supSem_le_iff (apply_nonneg _ P)).1 le_rfl t)

/-- A weight with a condition is monotone in the condition. -/
theorem condW_mono {P P' : Prop} (h : P → P') (w : ℝ) : condW P w ≤ condW P' w := by
  unfold condW
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h h₁) h₂
  · exact zero_le
  · exact le_rfl

/-- **The number `𝒩_Z` of Core `def:trivial-coordinates` is monotone in `Z`.** -/
theorem semZ_mono {X Z : Set (Tor (ellT S.L S.mT))} (h : X ⊆ Z) (j : ℕ) (β : ℝ) (w : QWeights) :
    semZ hG S X j β w ≤ semZ hG S Z j β w := by
  have hs : fineSet S X ⊆ fineSet S Z := fun _ hx ↦ h hx
  have hb : semB (N := N) S X j ≤ semB S Z j := sup_le_sup
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨hs hx.1, hs hx.2⟩) _) _)
    (supSem_mono (fun _ ↦ condW_mono (plaqIn_mono S hs) _) _)
  have h₁ : sem1 (N := N) S X j β ≤ sem1 S Z j β := sup_le_sup hb
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨hx.1.trans h, hx.2⟩) _) _)
  have h₀ : sem0 (N := N) S X j β ≤ sem0 S Z j β := sup_le_sup
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ hs hx) _) _)
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨hx.1.trans h, hx.2⟩) _) _)
  have h₂ : sem2 (N := N) S X j β ≤ sem2 S Z j β := sup_le_sup
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨hx.1, plaqIn_mono S hs hx.2⟩) _) _)
    (supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨hx.1, hx.2.1.trans h, hx.2.2⟩) _) _)
  have hp : semP (N := N) S X j ≤ semP S Z j :=
    supSem_mono (fun _ ↦ condW_mono (fun hx ↦ ⟨⟨hs hx.1.1, hs hx.1.2⟩, fun ν hν ↦
      ⟨plaqIn_mono S hs (hx.2 ν hν).1, plaqIn_mono S hs (hx.2 ν hν).2⟩⟩) _) _
  have key : ∀ {E : Type _} [AddCommGroup E] [Module ℂ E] {p q : Seminorm ℂ E} (_ : p ≤ q)
      (v : ℝ≥0) (f : QCoord hG S →ₗ[ℂ] E), v • p.comp f ≤ v • q.comp f :=
    fun hpq v f P ↦ mul_le_mul_of_nonneg_left (hpq (f P)) v.2
  exact sup_le_sup (sup_le_sup (key h₁ _ _) (key h₀ _ _))
    (sup_le_sup (key hb _ _) (sup_le_sup (key hp _ _) (key h₂ _ _)))

/-- The quintuple of the coordinates has its entries in `𝔤^c`. -/
theorem QCoord.inLie_toQuint (P : QCoord hG S) : P.toQuint.InLie G where
  A _ _ := (P _).2
  B _ _ := (P _).2
  K _ _ _ := (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (P _).2 (P _).2)
  ψ _ := (P _).2
  p _ _ := (P _).2
  skew μ ν x := by
    change (1 / 2 : ℂ) • (evQ hG S (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))) P -
      evQ hG S (Sum.inr (Sum.inr (Sum.inl (μ, ν, x)))) P) = -((1 / 2 : ℂ) • _)
    rw [← smul_neg]
    exact congrArg _ (neg_sub _ _).symm

/-- The quintuple of the coordinates is analytic in the coordinates. -/
theorem QCoord.anQuint_toQuint (P : QCoord hG S) :
    AnQuint (fun P : QCoord hG S ↦ P.toQuint) P := by
  have h : ∀ i, AnalyticAt ℂ (fun P : QCoord hG S ↦ evQ hG S i P) P := fun i ↦
    (LinearMap.toContinuousLinearMap (evQ hG S i)).analyticAt P
  exact ⟨fun ν x ↦ h (Sum.inl (ν, x)), fun ν x ↦ h (Sum.inr (Sum.inl (ν, x))),
    fun μ ν x ↦ ((h (Sum.inr (Sum.inr (Sum.inl (μ, ν, x))))).sub
      (h (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))))).fun_const_smul (c := (1 / 2 : ℂ)),
    fun x ↦ h (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))),
    fun ν x ↦ h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ν, x)))))⟩

end Mono

/-- **A holomorphic map of pairs over one gauge field is locally a family of the class** (Core
`def:pair-families`, `def:derived-terms`(i)): near a point of a finite-dimensional space at which
the map is analytic, if the pairs near this point lie in the class `𝔒` with the gauge field `U`. -/
theorem PairOn.InFamilyAt.of_eventually {n : ℕ} [NeZero n] {π : CubeGrid n} {G : GaugeGroup N}
    {𝔒 : PairSetsOver N π} {X : Finset π.Idx} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {q : V → PairOn N (π.unionSites X)} {x : V}
    (ha : AnalyticAt ℂ (toAmbient ∘ q) x) (U : Config N n)
    (hq : ∀ᶠ y in 𝓝 x, (q y, U) ∈ 𝔒 X ∧ (q y).MemComplexified G) :
    InFamilyAt G (overFamilies 𝔒 X) (overPairs 𝔒 X) q x := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa using e.symm.continuous.tendsto (e x)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (he.eventually (hq.and ha.eventually_analyticAt))
  have hb' : ∀ y ∈ WilsonLoop.polydisc (e x) (fun _ ↦ ε), y ∈ Metric.ball (e x) ε := fun y hy ↦
    (dist_pi_lt_iff hε).2 fun i ↦ mem_polydisc.1 hy i
  refine ⟨⟨_, e x, fun _ ↦ ε, q ∘ e.symm⟩, ⟨U, fun w hw ↦ (hb w (hb' w hw)).1.1⟩,
    fun w hw ↦ ?_, fun w hw ↦ ⟨⟨U, (hb w (hb' w hw)).1.1⟩, (hb w (hb' w hw)).1.2⟩, e,
    e.toContinuousLinearMap.analyticAt x, mem_polydisc.2 fun i ↦ Metric.mem_ball_self hε, ?_⟩
  · exact ((hb w (hb' w hw)).2.differentiableAt.comp w
      e.symm.differentiableAt).differentiableWithinAt
  · exact Eventually.of_forall fun y ↦ congrArg q (e.symm_apply_apply y)

section Read

variable [NeZero N] {C : CubeSystem}

section Domains

variable {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {X : Finset (Site C.size)}
  {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
  (hX : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' (X : Set (Site C.size)))
  (U : Config N (SequenceAverages.N0 D.toSeqDom)) (J : Form1 N (SequenceAverages.N0 D.toSeqDom))

omit [NeZero N] in
/-- The configuration of a pair of the fine lattice, read on a set of sites and on the bonds of its
set of the torus, is the restriction of the configuration. -/
theorem pairOnEquiv_fromFinerPair_fst :
    (pairOnEquiv hX (PairOn.fromFinerPair C X (U, J))).1 =
      restrictSupport D.toSeqDom (fineSet D.toSeqDom X') U := by
  funext b
  obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
  rw [pairOnEquiv_apply_fst, Equiv.symm_apply_apply]
  rfl

omit [NeZero N] in
/-- The second entry of a pair of the fine lattice, read on a set of sites, at the interior
bonds. -/
theorem pairOnEquiv_fromFinerPair_snd (b : XBonds D.toSeqDom X')
    (hb : IsInteriorBond D.toSeqDom (fineSet D.toSeqDom X') b.val.1 b.val.2) :
    (pairOnEquiv hX (PairOn.fromFinerPair C X (U, J))).2 b = J b.val.1 b.val.2 := by
  obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
  rw [pairOnEquiv_apply_snd, Equiv.symm_apply_apply]
  exact ite_eq_left ((isInteriorBond_fineSet_cast_iff hX).1 hb)

end Domains

omit [NeZero N] in
/-- The second entry of a pair of the fine lattice, read on a set of sites, has its values in
`𝔤^c`. -/
theorem fromFinerPair_J_mem {G : GaugeGroup N} (hG : G.LieInput) {X : Finset (Site C.size)}
    {q : Config N (SequenceAverages.N0 C.seqDom) × Form1 N (SequenceAverages.N0 C.seqDom)}
    (hq : ∀ μ x, q.2 μ x ∈ G.lieC) (b : bondsIn X) :
    (PairOn.fromFinerPair C X q).J b ∈ G.lieC := by
  simp only [PairOn.fromFinerPair, PairOn.interiorPart, PairOn.ofConfig_J]
  split_ifs
  · exact hq _ _
  · exact (G.lieCSubmodule hG).zero_mem

/-- The pair of a quintuple, read on a set, is analytic in the coordinates. -/
theorem analyticAt_fromFinerPair {G : GaugeGroup N} {hG : G.LieInput} (X : Finset (Site C.size))
    (P : QCoord hG C.seqDom) :
    AnalyticAt ℂ (PairOn.toAmbient ∘ fun Q : QCoord hG C.seqDom ↦ PairOn.fromFinerPair C X
      (Q.toQuint.cfg (aC C.seqDom), Q.toQuint.second (aC C.seqDom) hG)) P := by
  have h := (QCoord.anQuint_toQuint P).anQuintPair (a := aC C.seqDom) (hG := hG)
  refine AnalyticAt.prod (AnalyticAt.pi fun b ↦ ?_) (AnalyticAt.pi fun b ↦ ?_)
  · exact analyticAt_expMul (h.A _ _) (analyticAt_expMul (h.B _ _) analyticAt_const)
  · simp only [PairOn.fromFinerPair, PairOn.interiorPart, PairOn.ofConfig_J]
    split_ifs
    · exact h.second _ _
    · exact analyticAt_const

end Read

/-- The number `𝒩_Z` and the pair of a quintuple do not depend on the domains of a sequence: they
are the same on the lattice of the density and over the sequence `D`. -/
theorem semZ_seqDom {C : CubeSystem} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {G : GaugeGroup N} (hG : G.LieInput)
    (X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) (j : ℕ) (β : ℝ) (w : QWeights)
    (P : QCoord hG C.seqDom) :
    semZ hG C.seqDom X' j β w P = semZ hG D.toSeqDom X' j β w P := rfl

/-- The pairs of the quintuples form families in a class on the lattice of the density, if they lie
in the class on the torus with one gauge field.  Core `def:derived-terms`(i). -/
theorem isTrivialCoordinateFamily_torusOver [NeZero N] {C : CubeSystem} {R : ℕ} [NeZero R]
    {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}
    {hj : j ≤ C.k} {β : ℝ} {w : QWeights} (X : Finset (C.pi j hj).Idx) {Z : Finset (Site C.size)}
    (hXZ : (C.pi j hj).unionSites X ⊆ Z)
    {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)),
      Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X ×
        SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)}
    {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hX' : X' = C.toTorus ((C.pi j hj).unionSites X))
    (U : Config N C.size) (V : SupportedConfig D.toSeqDom (fineSet D.toSeqDom X') N)
    (hX : fineSet D.toSeqDom X' =
      Site.cast D.size_eq_N0 '' ((C.pi j hj).unionSites X : Set (Site C.size)))
    (hV : ∀ b, V (bondsInEquivOfEq hX b) = U b.1.1 b.1.2)
    (H : ∀ P : QCoord hG D.toSeqDom, semZ hG D.toSeqDom X' j β w P < 1 →
      ∀ q : RetainedSmallField.PairOn (N := N) D.toSeqDom X',
        q.1 = restrictSupport D.toSeqDom (fineSet D.toSeqDom X') (P.toQuint.cfg (aC D.toSeqDom)) →
        (∀ b : XBonds D.toSeqDom X', IsInteriorBond D.toSeqDom (fineSet D.toSeqDom X') b.val.1
          b.val.2 → q.2 b = P.toQuint.second (aC D.toSeqDom) hG b.val.1 b.val.2) →
        (∀ b, q.2 b ∈ G.lieC) → (q, V) ∈ 𝔒 X') :
    IsTrivialCoordinateFamily hG C ((C.pi j hj).unionSites X) Z j β w
      (overFamilies (torusOver D hj 𝔒) X) (overPairs (torusOver D hj 𝔒) X) := by
  have hZ : X' ⊆ C.toTorus Z := hX' ▸ C.toTorus_mono hXZ
  intro P hP
  have hsem : ∀ᶠ P' in 𝓝 P, semZ hG C.seqDom X' j β w P' < 1 :=
    (((semZ hG C.seqDom (C.toTorus Z) j β w).continuous_of_finiteDimensional.tendsto P).eventually
      (gt_mem_nhds hP)).mono fun P' h ↦ (semZ_mono hZ _ _ _ P').trans_lt h
  have hl : ∀ (P' : QCoord hG C.seqDom) (b : bondsIn ((C.pi j hj).unionSites X)),
      (PairOn.fromFinerPair C ((C.pi j hj).unionSites X) (P'.toQuint.cfg (aC C.seqDom),
        P'.toQuint.second (aC C.seqDom) hG)).J b ∈ G.lieC := fun P' b ↦
    fromFinerPair_J_mem hG (P'.inLie_toQuint.second_mem (aC C.seqDom) hG) b
  refine PairOn.InFamilyAt.of_eventually (analyticAt_fromFinerPair _ P) U
    (hsem.mono fun P' hP' ↦ ⟨?_, fun b ↦ ⟨P'.inLie_toQuint.cfg_mem (aC C.seqDom) hG _ _,
      hl P' b⟩⟩)
  rw [semZ_seqDom] at hP'
  have h₁ := pairOnEquiv_fromFinerPair_fst hX
    (QCoord.toQuint hG D.toSeqDom P' |>.cfg (aC D.toSeqDom))
    (QCoord.toQuint hG D.toSeqDom P' |>.second (aC D.toSeqDom) hG)
  have h₂ := pairOnEquiv_fromFinerPair_snd hX
    (QCoord.toQuint hG D.toSeqDom P' |>.cfg (aC D.toSeqDom))
    (QCoord.toQuint hG D.toSeqDom P' |>.second (aC D.toSeqDom) hG)
  have h₃ := H P' hP' _ h₁ h₂ fun b ↦ hl P' _
  rw [← mem_torusOver_iff hX' hX hV, Equiv.symm_apply_apply] at h₃
  exact h₃

/-- **The weights of `𝒩_Z` are within the bound of Core `cor:finer-background`**: the weights of
`eq:trivial-coordinates-norm` for the scale `j` are bounded by `Λ = 2³²√N L⁶C_J/ρ_{2,j}`, if the
radius does not decrease by more than the factor `2L³` from `j` to `j + 1`. -/
theorem StepRadii.IsValid.trivWeights_le_finerWeight [NeZero N] {S : SeqDom} {ρ : StepRadii}
    (hρ : ρ.IsValid N S.L) (hc : 0 < ρ.c) {j : ℕ} (h0 : 0 < ρ.ρ₀ j)
    (hj : ρ.ρ₀ j ≤ 2 * (S.L : ℝ) ^ 3 * ρ.ρ₀ (j + 1)) :
    (ρ.trivWeights S.L j).Le N (finerWeight N S.L ρ.CJ (ρ.ρ₂ j)) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₃ : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
  have hJ := hρ.one_le_CJ
  have hc₁ : ρ.c ≤ 1 := by
    have h₁ : (1 : ℝ) ≤ (13 + 3 * (1024 * N)) * ρ.CJ * ρ.Cα :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by have : (0 : ℝ) ≤ N := N.cast_nonneg
            linarith only [this]) hJ) hρ.one_le_Cα
    have h₂ : ρ.θ * ρ.β / 4 ≤ 1 := by
      linarith only [mul_le_of_le_one_left hρ.β_nonneg hρ.lt_one.le, hρ.β_le]
    exact (le_mul_of_one_le_left hc.le h₁).trans (hρ.step.trans h₂)
  refine StepRadii.trivWeights_le (S := S) hρ hc hc₁ (r₀ := ρ.ρ₀ j / (2 * (S.L : ℝ) ^ 3))
    (by positivity) (div_le_self h0.le (by linarith only [hL₃]))
    ((div_le_iff₀' (by positivity)).2 hj) (le_of_eq ?_)
  have hL₀ : (S.L : ℝ) ≠ 0 := (zero_lt_one.trans_le hL).ne'
  rw [StepRadii.ρ₂]
  field_simp

/-- **The numbers of a frame for the coordinates of the trivial pairs**: the conditions of Core
`lem:sets-in-spaces` and `cor:sets-second-family` on the block sizes, on the radii `ρ` of the pairs
of the constructions at the scales `j < k`, and on the radii `ᾱ₀`, `ᾱ₁` of the spaces, with the
numbers `m₁` and `c` of `exists_isTrivialCoordinateFamily`. -/
structure StepFrame.CoordinateNumbers [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    [CompactSpace G.carrier] (Φ : StepFrame C G) (m₁ : ℕ) (c : ℝ) : Prop where
  /-- The number `ϱ` of the derived configurations is at most that of the layers. -/
  ϱ_le : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb
  /-- The block sizes: `2(27 + L)M_c ≤ M`, and a box of `21L` cubes of the side `L^{m₁}`. -/
  block : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM
  m₁_le : m₁ ≤ C.eM
  box : C.L * (21 * C.L * C.L ^ m₁) ≤ C.L ^ C.eM
  /-- The radii are positive. -/
  ρ₀_pos : ∀ i, 0 < Φ.ρ.ρ₀ i
  c_pos : 0 < Φ.ρ.c
  ρ₁_pos : ∀ j < C.k, 0 < Φ.ρ.ρ₁ j
  /-- The radii of the pairs are small against those of the spaces. -/
  block_ρ₁ : ∀ j < C.k, (C.L : ℝ) ^ C.eM * Φ.ρ.ρ₁ j ≤ c
  ρ₁_le₀ : ∀ j < C.k, Φ.ρ.ρ₁ j ≤ c * Φ.c.ᾱ₀
  ρ₁_le₁ : ∀ j < C.k, Φ.ρ.ρ₁ j ≤ Φ.c.ᾱ₁
  ρ₀_le : ∀ j < C.k, Φ.ρ.ρ₀ j / Φ.ρ.CJ ≤ Φ.c.ᾱ₀
  /-- The radii of the spaces are small. -/
  ᾱ₀_le : (C.L : ℝ) ^ 2 * Φ.c.ᾱ₀ ≤ c
  ᾱ₁_le : (C.L : ℝ) * Φ.c.ᾱ₁ ≤ c

/-- **The classes of the densities of a run contain the families of the coordinates** (Core
`lem:trivial-coordinates`(i) and `cor:sets-second-family`, in the proof of
`prop:lower-scale-chain`): there are `m₁` and `c > 0`, which depend on `G`, `L` and the constants
of the derived configurations only, such that for a frame `Φ` with the conditions `HasClass` and
the numbers `CoordinateNumbers` the pairs of the quintuples with `𝒩_Z(P) < 1`, read on a set
`X ⊆ Z`, locally form holomorphic families in the sets of the second family of a scale `j < k`, over
the gauge field `1`. -/
theorem exists_isTrivialCoordinateFamily [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (m₁ : ℕ) (c : ℝ), 0 < c ∧
    ∀ {C : CubeSystem} (Φ : StepFrame C G), Φ.HasClass → C.L = R₀.L →
      Φ.Q₀.P.SameNumbers P₀ → Φ.CoordinateNumbers m₁ c →
    ∀ {j : ℕ} (hj : j ≤ C.k), j < C.k →
    ∀ (X : Finset (C.pi j hj).Idx) {Z : Finset (Site C.size)}, (C.pi j hj).unionSites X ⊆ Z →
      IsTrivialCoordinateFamily hG C ((C.pi j hj).unionSites X) Z j Φ.Pd.βd
        (Φ.ρ.trivWeights C.L j) (Φ.Sp.families j hj X) (Φ.Sp.derived j hj X) := by
  obtain ⟨m₁, c, hc, H⟩ :=
    exists_quint_mem_derivedOver G hG G.isClosed_mats hconn R₀ hR₀ P₀ hP₀
  refine ⟨m₁, c, hc, ?_⟩
  intro C Φ hΦ hL hSame h j hj hjk X Z hXZ
  have hn := hΦ.numbers j hj
  change IsTrivialCoordinateFamily hG C _ Z j _ _ (overFamilies (Φ.Sp.derivedOver j hj) X)
    (overPairs (Φ.Sp.derivedOver j hj) X)
  rw [hΦ.derivedOver_eq j hj]
  refine isTrivialCoordinateFamily_torusOver X hXZ rfl 1 (restrictSupport _ _ 1)
    (Φ.D₀.ef_preimage_toTorus _) (fun _ ↦ rfl) fun P hP q hq₁ hq₂ hq ↦
      derivedOver_subset_orbitOver (H Φ.D₀.toSeqDom Φ.Q₀ hL hSame h.ϱ_le h.block h.m₁_le h.box
        hΦ.valid h.ρ₀_pos h.c_pos (trivialRoot_mem_stepRoots Φ.c.hG le_rfl) hjk hjk hn.torus
        (h.ρ₁_pos j hjk) (h.block_ρ₁ j hjk) (h.ρ₁_le₀ j hjk) (h.ρ₁_le₁ j hjk) (h.ρ₀_le j hjk)
        h.ᾱ₀_le h.ᾱ₁_le (fun i hi ↦ ?_) (fun i hi ↦ ?_) Φ.cD Φ.roots hP q hq₁ hq₂ hq)
  · linarith only [hΦ.third₀ i (hi.trans hj), h.ρ₀_pos i]
  · linarith only [hΦ.third₁ i (hi.trans hj), hΦ.valid.ρ₁_nonneg i]

end CoreLean.WilsonLoop

end
