module

public import CoreLean.WilsonLoop.Core.MovedRootMembership
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsBase
public import CoreLean.WilsonLoop.Proof.LowerScaleActualFamilies
public import CoreLean.WilsonLoop.Proof.LowerScaleFrame

/-!
# The second family of the lower scales at real arguments

Core `prop:lower-scale-chain`, "The second family", cases (a) and (b): a term of the second family
is read at a pair which is smooth on a set containing the box of `def:trivial-coordinates`.  At an
argument with values in `G` and `𝔤`, as the backgrounds of the terms, the real minimiser roots and
their transforms by gauge transformations with values in `G`, the constant family has the properties
which `prop:finer-second-order` asks of the family of the pair: the logarithm in the smooth gauge is
real, and the pair stays in the set of the second family.  So the reading follows from the
smoothness of the pair and its membership in this set.

## Main statements

* `StepFrame.HasClass.gauge_mem_derived`, `StepFrame.HasClass.congr_mem_derived`: the sets of the
  second family of a frame are closed under the gauge transformations with values in `G`, and read
  the second entry at the interior bonds only.
* `IsSmoothPair.nonempty_smoothSecondRead`: a real smooth pair is read as in the cases (a) and (b).
* `StepFrame.HasClass.isSecondFineRead_of_baseRead`: the reading at a frame of a real argument with
  the data of `lem:base-smooth`.

## References

Core `prop:lower-scale-chain`, `prop:finer-second-order`, `def:derived-terms`(i), `def:smooth-pair`,
`lem:base-smooth`.
-/

@[expose] public section

noncomputable section

open Set

open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open Lattices SeqDom _root_.CoreLean.RetainedVariational RetainedSmallField PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The sets of the second family of a frame -/

section Class

variable {C : CubeSystem} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R}
  {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)),
    Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X ×
      SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)}

/-- The pairs of a class on the lattice of the density are those whose pair on the torus is in the
class there: every gauge field on the bonds of the set is the restriction of a configuration. -/
theorem mem_overPairs_torusOver_iff {j : ℕ} {hj : j ≤ C.k} {F : Finset (C.pi j hj).Idx}
    {q : PairOn N ((C.pi j hj).unionSites F)} :
    q ∈ overPairs (torusOver D hj 𝔒) F ↔
      pairOnEquiv (D.ef_preimage_toTorus ((C.pi j hj).unionSites F)) q ∈
        pairsOver (S := D.toSeqDom) 𝔒 (C.toTorus ((C.pi j hj).unionSites F)) := by
  refine ⟨mem_overPairs_torusOver, fun ⟨V, hV⟩ ↦ ?_⟩
  let e := bondsInEquivOfEq (D.ef_preimage_toTorus ((C.pi j hj).unionSites F))
  let V' : Config N C.size := fun μ x ↦
    if hb : (μ, x) ∈ bondsIn ((C.pi j hj).unionSites F) then V (e ⟨(μ, x), hb⟩) else 1
  have h : torusConfig D hj F V' = V := funext fun b ↦ by
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [torusConfig_apply]
    exact dite_eq_left b.2
  have h' : (pairOnEquiv (D.ef_preimage_toTorus ((C.pi j hj).unionSites F)) q,
      torusConfig D hj F V') ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites F)) := by
    rw [h]
    exact hV
  exact ⟨V', h'⟩

variable [NeZero N] [CompactSpace G.carrier] {Φ : StepFrame C G} {j : ℕ} {hj : j ≤ C.k}
  {F : Finset (C.pi j hj).Idx} {q q' : PairOn N ((C.pi j hj).unionSites F)}

/-- The sets of the second family of a frame, read on the torus. -/
theorem StepFrame.HasClass.mem_derived_iff (hΦ : Φ.HasClass) :
    q ∈ Φ.Sp.derived j hj F ↔
      pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F)) q ∈
        pairsOver (S := Φ.D₀.toSeqDom) (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j
          Φ.c.ᾱ₀ Φ.c.ᾱ₁) (C.toTorus ((C.pi j hj).unionSites F)) := by
  rw [DensitySpaces.derived, hΦ.derivedOver_eq j hj]
  exact mem_overPairs_torusOver_iff

/-- **The sets of the second family of a frame are closed under the gauge transformations with
values in `G`** (Core `def:evaluation-pairs`(i), the simultaneous `G`-transforms of a
formation). -/
theorem StepFrame.HasClass.gauge_mem_derived (hΦ : Φ.HasClass) (hq : q ∈ Φ.Sp.derived j hj F)
    (w : Site C.size → G.carrier) : q.gauge (fun x ↦ w x) ∈ Φ.Sp.derived j hj F := by
  obtain ⟨U, hU⟩ := hΦ.mem_derived_iff.1 hq
  refine hΦ.mem_derived_iff.2 ⟨_, Set.mem_of_eq_of_mem (congrArg (Prod.mk · _) ?_)
    (gauge_mem_orbitOver hU (v := fun x ↦ w (x.cast Φ.D₀.size_eq_N0.symm)) fun x ↦ (w _).2)⟩
  exact pairOnEquiv_gauge _ _ q

/-- **The sets of the second family of a frame read the second entry at the interior bonds only**
(Core `def:derived-terms`(i)). -/
theorem StepFrame.HasClass.congr_mem_derived (hΦ : Φ.HasClass) (hq : q ∈ Φ.Sp.derived j hj F)
    (h : q.EqOnInterior q') (hJ : ∀ b, q'.J b ∈ G.lieC) : q' ∈ Φ.Sp.derived j hj F := by
  obtain ⟨U, hU⟩ := hΦ.mem_derived_iff.1 hq
  let hX := Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F)
  refine hΦ.mem_derived_iff.2 ⟨U, orbitOver_congr_interior hU (funext fun b ↦ ?_)
    (fun b hb ↦ ?_) fun b ↦ hJ _⟩
  · exact (congrFun h.1 ((bondsInEquivOfEq hX).symm b)).symm
  · obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
    have e (p : PairOn N ((C.pi j hj).unionSites F)) :
        (pairOnEquiv hX p).2 (bondsInEquivOfEq hX b) = p.J b :=
      (pairOnEquiv_apply_snd hX p _).trans (congrArg p.J (Equiv.symm_apply_apply _ b))
    exact (e q').trans ((h.2 b ((isInteriorBond_fineSet_cast_iff hX).1 hb)).symm.trans (e q).symm)

end Class

/-! ### The constant family of a real pair -/

/-- The constant map at a pair with values in `G^c` and `𝔤^c` of a class is locally a family of the
class (Core `def:pair-families`). -/
theorem PairOn.InFamilyAt.const {n : ℕ} [NeZero n] {π : CubeGrid n} {𝔒 : PairSetsOver N π}
    {X : Finset π.Idx} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {p : PairOn N (π.unionSites X)} (hp : p ∈ overPairs 𝔒 X) (hG : p.MemComplexified G) (x : V) :
    InFamilyAt G (overFamilies 𝔒 X) (overPairs 𝔒 X) (fun _ ↦ p) x := by
  obtain ⟨U, hU⟩ := hp
  exact .of_eventually analyticAt_const U (.of_forall fun _ ↦ ⟨hU, hG⟩)

variable {C : CubeSystem} {j i : ℕ} {β h t β' : ℝ}

/-- A pair which is real at the interior bonds is read on the fine lattice as a real pair. -/
theorem PairOn.isRealPair_finerPair {Y : Finset (Site C.size)} {q : PairOn N Y}
    (hq : q.interiorPart.IsReal G) : IsRealPair G (q.finerPair C) := by
  have h : q.interiorPart.finerPair C = q.finerPair C := by
    have h₁ : q.interiorPart.interiorPart = q.interiorPart := by
      ext b : 2
      · rfl
      · simp only [interiorPart]
        split_ifs <;> rfl
    simp only [finerPair, h₁]
    rfl
  exact h ▸ hq.finerPair

/-- **A real smooth pair is read as in the cases (a) and (b)** (Core `prop:lower-scale-chain`, "The
second family"): a pair `q` which is smooth on `Y ⊇ Z` with the constants `(h, t, β')`, `h ≤ 1`,
`t ≤ 1/2`, and has its values in `G` and, at the interior bonds, in `𝔤`, satisfies the hypotheses of
`prop:finer-second-order` with the constant family, if the pair which the term reads on `X ⊆ Z` lies
in the class. -/
theorem IsSmoothPair.nonempty_smoothSecondRead {π : CubeGrid C.size} {𝔒 : PairSetsOver N π}
    {X : Finset π.Idx} {Y Z : Finset (Site C.size)} {q : PairOn N Y}
    (H : IsSmoothPair (S := C.toScales) G j β h t β' q) (hG : G.LieInput)
    (hc : G.carrier ≤ G.complexified) (hh : h ≤ 1) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q.interiorPart.IsReal G) (hXZ : π.unionSites X ⊆ Z) (hZY : Z ⊆ Y)
    {p : PairOn N (π.unionSites X)} (he : (q.restrict (hXZ.trans hZY)).EqOnInterior p)
    (hp : p ∈ overPairs 𝔒 X) (hi : (q.restrict (hXZ.trans hZY)).interiorPart ∈ overPairs 𝔒 X) :
    Nonempty (SmoothSecondRead C G hXZ j β h t β' (overFamilies 𝔒 X) (overPairs 𝔒 X) p) := by
  obtain ⟨u, A, F, hr⟩ := H
  have h₀ := C.spacing_pos 0
  -- the logarithm in the smooth gauge is real
  have hA (b) (hb : b ∈ bondsIn Y) : A b.1 b.2 ∈ G.lie := by
    refine mem_lie_of_expMul_mem_carrier (S := C.toScales) hG (U := 1) (hr.A_mem b hb) ?_ ?_
    · have h₁ := (mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le)
        (norm_nonneg _)).trans (hr.norm_A_le b hb)
      exact (h₁.trans ((mul_le_of_le_one_left ht.1 hh).trans ht.2)).trans_lt
        (by linarith only [Real.log_two_gt_d9])
    · have h₂ := hr.U_eq ⟨b, hb⟩
      have h₃ : (q.gauge fun x ↦ u x).U ⟨b, hb⟩ ∈ G.carrier :=
        G.carrier.mul_mem (G.carrier.mul_mem (u _).2 (hq ⟨b, hb⟩).1) (G.carrier.inv_mem (u _).2)
      rw [h₂] at h₃
      have h₄ : expMul (C.spacing 0 : ℂ) A (1 : GField G C.size).toConfig b.1 b.2 =
          expU ((Complex.I * C.spacing 0) • A b.1 b.2) := by
        simp [expMul, GField.toConfig]
      rwa [h₄]
  have hf : PairOn.fromFinerPair C (π.unionSites X) (q.finerPair C) =
      (q.restrict (hXZ.trans hZY)).interiorPart := PairOn.fromFinerPair_finerPair _ q
  have hreal := PairOn.isRealPair_finerPair hq
  refine ⟨{ Y := Y
            contains := hZY
            dim := 1
            family :=
              { Ω := univ
                isOpen := isOpen_univ
                convex := convex_univ
                conj := fun _ _ ↦ mem_univ _
                u := u
                pair := fun _ ↦ q
                A := fun _ ↦ A
                F := fun _ ↦ F
                rep := fun _ _ ↦ hr }
            point := 0
            mem := mem_univ _
            mem_pairs := hp
            agrees := he
            analytic := ?_
            real_log := ?_
            real_pair := fun _ _ _ ↦ hreal
            along := fun s _ ↦ ?_ }⟩
  · intro s _
    constructor <;> intros <;> simp only [SmoothTermFamily.coords] <;> exact analyticAt_const
  · intro s _ _ μ x
    suffices ∀ {k : ℕ} (e : C.size = k) (y : Site k),
        ((smoothQuint Y A F).cast e).B μ y ∈ G.lie from this C.size_eq_N0 x
    rintro _ rfl y
    simp only [Quint.cast_rfl, smoothQuint]
    split_ifs with hb
    exacts [hA _ hb, G.zero_mem_lie]
  · have hm : (q.restrict (hXZ.trans hZY)).interiorPart.MemComplexified G := by
      rw [← hf]
      intro b
      have hb := PairOn.isReal_fromFinerPair (π.unionSites X) hreal b
      exact ⟨hc hb.1, GaugeGroup.lie_subset_lieC hb.2⟩
    simp only [hf]
    exact .const hi hm s

/-! ### The reading at a frame -/

variable [NeZero N] [CompactSpace G.carrier] {Φ : StepFrame C G} {hj : j ≤ C.k} {Pe : Type*}

/-- **The second family at a real argument of a frame** (Core `prop:lower-scale-chain`, "The second
family", case (a)): an argument with values in `G` and, at the interior bonds, in `𝔤`, which has the
data of `lem:base-smooth` on the box of `def:trivial-coordinates` in the unit `a_i`, and whose pair
on the domain `X` lies in the set `𝔓_j(X)` of the frame, is read as `prop:finer-second-order` asks,
with every common bound `s ≥ t`.  The membership at the moves of a real root is
`exists_ofCurrent_move_mem_derived`, with `StepFrame.HasClass.gauge_mem_derived` for the
transforms. -/
theorem StepFrame.HasClass.isSecondFineRead_of_baseRead (hΦ : Φ.HasClass) {hG : G.LieInput}
    (hj₁ : 1 ≤ j) (hji : j ≤ i) {X : Finset (C.pi j hj).Idx} {Z : Finset (Site C.size)}
    (hZ : (C.pi j hj).unionSites X ⊆ Z) {A : TermArgument N C.size Pe} {s : ℝ}
    (hβ' : β' ∈ Ioc 0 Φ.Pd.βd) (ht : t ∈ Ioc 0 s) (hs : t ≤ 1 / 2)
    (H : Nonempty (A.BaseRead (C := C) hG Z j i Φ.Pd.βd t β'))
    (hU : ∀ b ∈ bondsIn Z, A.config b.1 b.2 ∈ G.carrier)
    (hJ : ∀ b ∈ innerBondsIn Z, A.entry b.1 b.2 ∈ G.lie)
    (hmem : A.pairOn _ ∈ Φ.Sp.derived j hj X) :
    IsSecondFineRead hG C hZ j i Φ.Pd.βd ((C.L : ℝ) ^ (i - j))⁻¹ s (Φ.Sp.families j hj X)
      (Φ.Sp.derived j hj X) (A.pairOn _) := by
  have hsm := H.some.isSmoothPair ⟨hj₁, hj⟩ hji ⟨Φ.Pd.βd_pos, Φ.Pd.βd_lt_one.le⟩ hβ'
  rw [C.spacing_div_spacing_eq_inv_pow hji] at hsm
  refine .inl ⟨t, ht, β', hsm.nonempty_smoothSecondRead hG hΦ.complex
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))) ⟨ht.1.le, hs⟩
    (fun b ↦ ⟨hU b b.2, ?_⟩) hZ Subset.rfl (.refl _) hmem
    (hΦ.congr_mem_derived hmem (PairOn.eqOnInterior_interiorPart _) fun b ↦ ?_)⟩
  · simp only [PairOn.interiorPart]
    split_ifs with hb
    exacts [hJ b hb, G.zero_mem_lie]
  · simp only [PairOn.interiorPart]
    split_ifs with hb
    · exact GaugeGroup.lie_subset_lieC (hJ b (innerBondsIn_mono hZ hb))
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

end CoreLean.WilsonLoop

end
