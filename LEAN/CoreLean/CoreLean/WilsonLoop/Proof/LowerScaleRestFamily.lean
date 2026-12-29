module

public import CoreLean.WilsonLoop.Core.LowerScaleActualCoordinates
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamily
public import CoreLean.WilsonLoop.Proof.LowerScaleActualFamilies

/-!
# Continuation of the finer terms at the third configuration

## Main statements

* `SecondMoveFamily.IsThirdRead` specifies a moved family over the fixed
  field U_R of Core `prop:third-pair` and the hypotheses on its real slice.
* `RegularFamily.IsRegularAlong.norm_sub_le_of_third` applies
  `prop:finer-second-order` in `prop:lower-scale-chain`.

We compare c₁, R, the pair in the smooth gauge and the corrected pair P₁
only on the real slice. On the complex family we need the derived term at
c₁ and analyticity of the fields and resulting second entry of P₁.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open SequenceOperators PairConcrete LatticePaths Blocks RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem}
  {X Y Z : Finset (Site C.size)} {i j m : ℕ} {β t β' r d s : ℝ}

/-- **The pair of a configuration which is a gauge field on the bonds of `X`** is real, with the
second entry at the interior bonds only: there the current reads the bonds of `X` (Core
`def:current`). -/
theorem PairOn.isReal_interiorPart_ofCurrent {n : ℕ} [NeZero n] {X : Finset (Site n)} {a : ℂ}
    (hG : G.LieInput) (ha : a.im = 0) {U : Config N n}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) :
    (PairOn.ofCurrent a hG X U).interiorPart.IsReal G := by
  classical
  let U' : Config N n := fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1
  have hU' : LatticeKappa.IsGField G U' := fun μ x ↦ by
    simp only [U']
    split_ifs with hb
    exacts [hU _ hb, G.carrier.one_mem]
  have he : EqOnBondsIn X U U' := fun b hb ↦ (ite_eq_left hb).symm
  intro b
  refine ⟨hU b b.2, ?_⟩
  simp only [PairOn.interiorPart, PairOn.ofCurrent, PairOn.ofConfig_J]
  split_ifs with hb
  · rw [current_congr_of_eqOnBondsIn a hG he hb]
    exact (PairOn.isReal_ofCurrent (X := X) hG ha hU' b).2
  · exact G.zero_mem_lie

namespace SecondMoveFamily

/-- Core `prop:third-pair` on the reading box Y. The fixed field is U_R.
The transition gauge, the initial logarithm and the move need reality only
at real parameters. Only the interior bonds of X carry the second entry. -/
structure IsThirdRead (M : SecondMoveFamily hG C Y j i β t β' r d m)
    (D : ThirdPairData N C.toScales) (c : (Fin m → ℂ) → Config N C.size)
    (k w : (Fin m → ℂ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (𝒜 : Set (PolydiscFamily (PairOn N X))) (𝔓 : Set (PairOn N X)) : Prop where
  base_eq : M.U = D.gaugeField
  pair_eq : ∀ y ∈ M.Ω, M.pair y = (D.withThird (c y) (k y) (w y)).pair hG Y
  along : ∀ y ∈ M.Ω, PairOn.InFamilyAt G 𝒜 𝔓
    (fun z ↦ (PairOn.ofCurrent (C.spacing 0) hG X (c z)).interiorPart) y
  real_gauge : ∀ y ∈ M.Ω, star y = y → ∀ x,
    (D.withThird (c y) (k y) (w y)).gauge x ∈ G.carrier
  real_base : ∀ b ∈ bondsIn Y, M.A b.1 b.2 ∈ G.lie
  real_move : ∀ y ∈ M.Ω, star y = y → ∀ b ∈ bondsIn Y, M.B y b.1 b.2 ∈ G.lie

variable {M : SecondMoveFamily hG C Y j i β t β' r d m}
  {D : ThirdPairData N C.toScales} {c : (Fin m → ℂ) → Config N C.size}
  {k w : (Fin m → ℂ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝒜 : Set (PolydiscFamily (PairOn N X))} {𝔓 : Set (PairOn N X)}

private theorem IsThirdRead.real_coords
    (H : M.IsThirdRead D c k w 𝒜 𝔓) (hji : j ≤ i)
    (ht : t ≤ 1 / 512) (hr : r ≤ 1 / 512)
    {z} (hz : z ∈ M.Ω) (hreal : star z = z) (μ x) :
    (M.coords z).A μ x ∈ G.lie ∧ (M.coords z).B μ x ∈ G.lie := by
  suffices ∀ {l : ℕ} (e : C.size = l) (y : Site l) (F : SecondEntryForms N C.size),
      ((smoothQuint Y (movedForm (C.spacing 0) (AdF1 (fun u ↦ M.u u) (M.B z)) M.A) F).cast
        e).A μ y ∈ G.lie ∧
      ((smoothQuint Y (movedForm (C.spacing 0) (AdF1 (fun u ↦ M.u u) (M.B z)) M.A) F).cast
        e).B μ y ∈ G.lie from this C.size_eq_N0 x _
  rintro _ rfl y F
  refine ⟨G.zero_mem_lie, ?_⟩
  simp only [Quint.cast_rfl, smoothQuint]
  split_ifs with hb
  · exact (M.move z hz).real_log M.base hji ht hr H.real_base (H.real_move z hz hreal) μ y hb
  · exact G.zero_mem_lie

private theorem IsThirdRead.real_restrict (H : M.IsThirdRead D c k w 𝒜 𝔓)
    (hXY : X ⊆ Y) {y} (hy : y ∈ M.Ω) (hr : star y = y) :
    PairOn.fromFinerPair C X ((M.pair y).finerPair C) =
      (PairOn.ofCurrent (C.spacing 0) hG X (c y)).interiorPart.gauge
        (D.withThird (c y) (k y) (w y)).gauge := by
  rw [PairOn.fromFinerPair_finerPair hXY, H.pair_eq y hy, ThirdPairData.pair,
    ThirdPairData.config, PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ (H.real_gauge y hy hr),
    PairOn.restrict_gauge, PairOn.restrict_ofCurrent]
  ext b : 2
  · rfl
  · simp only [PairOn.interiorPart, PairOn.gauge_J]
    split_ifs
    · rfl
    · simp [Ad]

/-- The pair of `c₁` read on `X` is real on the real slice: `R = c₁^t` is the move of the real base
by a real field, and the transformation `t` is real there. -/
private theorem IsThirdRead.isReal_third (H : M.IsThirdRead D c k w 𝒜 𝔓)
    (hXY : X ⊆ Y) {y} (hy : y ∈ M.Ω) (hr : star y = y) :
    (PairOn.ofCurrent (C.spacing 0) hG X (c y)).interiorPart.IsReal G := by
  refine PairOn.isReal_interiorPart_ofCurrent hG (Complex.ofReal_im _) fun b hb ↦ ?_
  have hbY := bondsIn_mono hXY hb
  have hg := H.real_gauge y hy hr
  have h₁ : (M.pair y).U ⟨b, hbY⟩ = (c y).gauge (D.withThird (c y) (k y) (w y)).gauge b.1 b.2 := by
    rw [H.pair_eq y hy]; rfl
  have h₂ : (c y).gauge (D.withThird (c y) (k y) (w y)).gauge b.1 b.2 ∈ G.carrier := by
    rw [← h₁, (M.move y hy).cfg]
    exact expMul_apply_mem_carrier _ (H.real_move y hy hr b hbY) (M.real_base b hbY)
  have h₃ := G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hg b.2)) h₂)
    (hg (b.2 + unit _ b.1))
  simpa only [Config.gauge, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h₃

end SecondMoveFamily

/-- **The third configuration in Core `prop:lower-scale-chain`.** The
term is evaluated on c₁, while the smooth representation is on R. Reality of
the transformation between them is required only on the real slice. -/
theorem RegularFamily.IsRegularAlong.norm_sub_le_of_third [NeZero N]
    {π g : CubeGrid C.size} {E : RegularFamily N π g} {𝔒 : PairSetsOver N π}
    {E₀ κ h Λ δ : ℝ} {W : QWeights}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ) (hsimple : G.IsSimple)
    (hji : j < i) (hi : i ≤ C.k) (he : h = C.spacing j / C.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 512)) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 512))
    (hd : 0 ≤ d) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hs : secondMoveSize t r d ≤ s) (hs₀ : 0 < s)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : g.Idx} (hz : z ∈ g.pointsIn (π.unionSites X)) (hZ : π.unionSites X ⊆ Z)
    {x₀ crd} (hg : BoxGeom C.seqDom (C.toTorus Z) j δ x₀ crd) (hw : W.Le N Λ)
    (hc : IsTrivialCoordinateFamily hG C (π.unionSites X) Z j β W
      (overFamilies 𝔒 X) (overPairs 𝔒 X))
    (hsize : δ * (h * s) ≤ 1 / 2048)
    (hσ : Λ * δ * (3 * h ^ 2 * s + (h * s) ^ 2) ≤ 1 / 4)
    (hY : Z ⊆ Y) (hp : IsGeodesicallyConvexAt Y (C.spacing i))
    {M : SecondMoveFamily hG C Y j i β t β' r d m}
    {D : ThirdPairData N C.toScales} {c : (Fin m → ℂ) → Config N C.size}
    {k w : (Fin m → ℂ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : M.IsThirdRead D c k w (overFamilies 𝔒 X) (overPairs 𝔒 X))
    (ha : ∀ y ∈ M.Ω, AnQuintPair (aC C.seqDom) hG
      (fun u ↦ (M.coords u).fin (S := C.seqDom) hG (C.toTorus Z) x₀ crd) y)
    {y} (hy : y ∈ M.Ω) :
    ‖E X (PairOn.ofCurrent (C.spacing 0) hG (π.unionSites X) (c y)).interiorPart z -
      E X .trivial z‖ ≤ 8 * (E₀ * Real.exp (-(κ * π.linSize X))) *
        (Λ * δ * (3 * h ^ 2 * s + (h * s) ^ 2)) ^ 2 := by
  subst h
  have hf := hE.trivTerm hX hz hZ hc
  have hj := hji.le.trans hi
  have hpos := div_pos (C.spacing_pos j) (C.spacing_pos i)
  have h₃ : 3 * (C.spacing j / C.spacing i) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (C.spacing_pos i), one_mul]
    refine le_trans ?_ (C.spacing_monotone (show j + 1 ≤ i from hji))
    rw [C.spacing_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.three_le_L) (C.spacing_pos j).le
  have hh : C.spacing j / C.spacing i ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos.le, by linarith⟩
  have hδ : 0 < δ := zero_lt_one.trans_le hg.one_le
  have hΛ := hw.pos
  have hn : FinerSize δ (C.spacing j / C.spacing i * s)
      (3 * (C.spacing j / C.spacing i) ^ 2 * s) :=
    ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hpos hs₀).le],
      hsize⟩
  have hw' := hw.small (M := δ * (3 * (C.spacing j / C.spacing i) ^ 2 * s +
    (C.spacing j / C.spacing i * s) ^ 2)) (by positivity) (mul_assoc _ _ _).symm.le
    (by positivity) hσ
  have hprod : (1 + 8 * t) * r ≤ 1 / 8 :=
    (mul_le_mul (show 1 + 8 * t ≤ 2 by linarith [ht.2]) hr.2 hr.1 (by norm_num)).trans
      (by norm_num)
  have rep (u) (hu : u ∈ M.Ω) :=
    (M.move u hu).rep hG hp (by omega) ⟨ht.1, by linarith [ht.2]⟩ hr.1 hprod hd hβ hs
      M.real_base M.base
  have hl (u) (hu : u ∈ M.Ω) : (M.coords u).InLie G :=
    ((rep u hu).smoothQuint_inLie hG).cast _
  have num (u) (hu : u ∈ M.Ω) : (M.coords u).Num (S := C.seqDom) (C.toTorus Z) j β
      (C.spacing j / C.spacing i * s) (3 * (C.spacing j / C.spacing i) ^ 2 * s) :=
    (rep u hu).smoothQuint_num hj hY hh hs₀.le hβ.1 (hn.bounds hg.one_le).2.1
  have near (u) (hu : u ∈ M.Ω) := (num u hu).near_of_size hg hn
  have mem (u) (hu : u ∈ M.Ω) := (hl u hu).fin (hG := hG) (near u hu)
  have size (u) (hu : u ∈ M.Ω) := (num u hu).semZ_fin_le_of_size (hG := hG)
    hj hβ.1 hβ.2 hg hn (hl u hu) hw'
  let q := fun u ↦ (PairOn.ofCurrent (C.spacing 0) hG Y (c u)).finerPair C
  have eq (u) : PairOn.fromFinerPair C (π.unionSites X) (q u) =
      (PairOn.ofCurrent (C.spacing 0) hG (π.unionSites X) (c u)).interiorPart :=
    PairOn.fromFinerPair_finerPair (hZ.trans hY) _
  have along (u) (hu : u ∈ M.Ω) :
      AnalyticAt ℂ (fun v ↦ E X (PairOn.fromFinerPair C (π.unionSites X) (q v)) z) u := by
    simp only [eq]
    exact (H.along u hu).analyticAt (hE.along hX hz)
  suffices heq : ∀ u ∈ M.Ω, star u = u →
      E X (PairOn.fromFinerPair C (π.unionSites X)
        (((M.coords u).fin (S := C.seqDom) hG (C.toTorus Z) x₀ crd).cfg (aC C.seqDom),
         ((M.coords u).fin (S := C.seqDom) hG (C.toTorus Z) x₀ crd).second (aC C.seqDom) hG)) z =
      E X (PairOn.fromFinerPair C (π.unionSites X) (q u)) z by
    have hb := hf.family_norm_sub_le_of_anQuintPair hsimple M.isOpen M.convex M.conj
      ha mem hw'.pos hw'.le size (q := q) along heq hy
    simpa only [eq, PairOn.fromFinerPair_one_zero] using hb
  intro u hu hreal
  have hfg (x) : (M.coords u).fg (S := C.seqDom) x₀ crd x ∈ G.carrier := by
    refine RetainedSmallField.expU_mem_of_lie ?_
    refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb ↦ hG.add_mem a ha b hb)
      G.zero_mem_lie fun ν _ ↦ ?_
    obtain ⟨h₁, h₂⟩ := H.real_coords hji.le ht.2 hr.2 hu hreal ν x₀
    exact G.smul_mem_lie (hG.add_mem _ h₁ _ h₂) _
  have hmem := hf.mem _ ((size u hu).trans_lt (hw'.le.trans_lt (by norm_num)))
  rw [QCoord.toQuint_ofQuint (mem u hu)] at hmem
  have h₁ := PairOn.fromFinerPair_gauge hZ
    (q := ((M.coords u).cfg (aC C.seqDom), (M.coords u).second (aC C.seqDom) hG))
    (q' := (((M.coords u).fin (S := C.seqDom) hG (C.toTorus Z) x₀ crd).cfg (aC C.seqDom),
      ((M.coords u).fin (S := C.seqDom) hG (C.toTorus Z) x₀ crd).second (aC C.seqDom) hG))
    (u := (M.coords u).fg (S := C.seqDom) x₀ crd) (fun _ _ hx ↦ Quint.fin_cfg (near u hu) hx)
    (fun _ _ hx ↦ Quint.fin_second (near u hu) (hl u hu).A (hl u hu).B hx)
  have hpair := (rep u hu).smoothQuint_pair hG hY
  have h₂ := PairOn.fromFinerPair_gauge hZ (q := (M.pair u).finerPair C)
    (q' := ((M.coords u).cfg (aC C.seqDom), (M.coords u).second (aC C.seqDom) hG))
    (u := Site.castGauge C.size_eq_N0 M.u) hpair.1 hpair.2
  rw [h₁, h₂, H.real_restrict (hZ.trans hY) hu hreal, PairOn.gauge_gauge,
    PairOn.gauge_gauge, eq]
  refine hE.gauge_invariant X hX z hz _ (H.along u hu).mem.1
    (H.isReal_third (hZ.trans hY) hu hreal) _ (fun x ↦
    G.carrier.mul_mem (G.carrier.mul_mem (hfg _) (Site.castGauge_mem C.size_eq_N0 M.u _))
      (H.real_gauge u hu hreal x)) ?_
  rw [Set.mem_preimage] at hmem
  rwa [h₁, h₂, H.real_restrict (hZ.trans hY) hu hreal, PairOn.gauge_gauge,
    PairOn.gauge_gauge] at hmem

end CoreLean.WilsonLoop

end
