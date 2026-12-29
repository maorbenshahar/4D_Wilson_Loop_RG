module

public import CoreLean.WilsonLoop.Core.ChainCutoffBounds
public import CoreLean.WilsonLoop.Core.CutSourceForms
public import CoreLean.WilsonLoop.Core.LiftEstimate
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SecondPairSourceFrame
public import CoreLean.WilsonLoop.Core.SurfaceMoveOfFrame

/-!
# The source of the third field

Core `lem:cut-source-size`: there is one number `C₃₉` such that the source term `𝔣' = G̃(s₁)𝔧` of
the third field, in the frame, satisfies `eq:cut-source-supposition` with
`Σ = C₃₉ e^{112κ₁}(α₀ + r + γ_c)`.

## Main statements

* `Label.exists_decaysFrom_cutSource`: **the lemma**, under its suppositions (a), (b), (c)
  (`Label.AreSmallOld.IsCutSourceData`) and (d) (`DomainSeq.IsCubeFieldDefined`).  Its conclusion
  is the hypothesis `eq:cut-source-supposition` of `Label.exists_thirdField_boundary` and of
  `Label.AreSmallOld.AreRealBodyFields`.
* `Label.exists_decaysFrom_cubeForce_pairSource`: the same at any frame of the source
  (`Label.AreSmallOld.IsSourceFrame`), without a bound of the transformation.
* `Label.exists_decaysFrom_cubeForce_smoothPairSource`: the lemma at the pair `𝒫₂` of the third
  field, with (b), (c) from the conclusions of `lem:second-pair-frame`
  (`Label.AreSmallOld.IsSecondPairFrame`) and the functions `θ`, `θ₁` of `def:chain-fields`.

## Implementation notes

* **The numbers.**  `C₃₉` and the bound `r₀` of `r` come before `M_c`, the lattice, the label, the
  components and the parameters.  They depend on `L`, `G` and the numbers `C₁₉`, `c_□` of
  `prop:parameter-field`: the numbers of the estimate of the lifts depend on `L` and `G` only
  (`Label.exists_hasLiftEstimate`).  They do not depend on `β ≤ 1`.  After them comes a lower bound
  of `M_c`, for `a_h‖∂θ‖_∞ ≤ 1`.
* **(a)** is the conclusion of `lem:inner-regular`: the field `U₂` of the term, continued by `1` off
  `𝒲₂`, is regular for the old sequence with the bound `α₀`.
* **(d)** is `DomainSeq.IsCubeFieldDefined`: `prop:parameter-field` applies at the frame of the
  field, by `lem:glued-admissible`.  The part of (d) for the outer part of the cut sequence is not
  used, since the transpose of the averages is estimated directly.
* **The Dirichlet domain** of the families is any set which contains the sites of `N_𝒲`, where the
  source is not zero.  On the torus this condition is empty, and a tactic proves it.
* **(b)** is `IsSurfaceMove`.  The field `V` is the one of (d): `U'` on the bonds of `𝒴`, so that it
  is `1` near `𝒲₂`, and `U₂` on those of `𝒲₂`.  The form `𝔞''` is given off `𝒲₂` and is continued by
  `0` to the bonds of `𝒲₂`, next to which it vanishes.
* **(c)** has the units of the outer part of the cut sequence, as in the Core.  The forms are used
  beyond `4M_c a_h` of `𝒲₂` only, where these are the units of the old sequence.
* **The frame of the field.**  The Core forms the field in the frame `𝗄₂`.  Here it is any frame
  `F` of the pair whose transformation differs from `𝗄₂` by one with values in `G`: this is `𝗄₂`
  itself, and also any real transformation if `𝗄₂` is real.

## References

* Core `lem:cut-source-size`, `lem:boundary-field-third`, `eq:cut-source-supposition`,
  `lem:second-pair-frame`, `def:chain-fields`, `prop:parameter-field`(vii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceOperators

variable {N : ℕ} {G : GaugeGroup N}

/-! ### A change of the frame of a pair -/

/-- **Two frames of one pair in divergence form**: if `U^k = W^{k'}` on the bonds of `X`, with
`k'⁻¹k` in `G` on `X`, then forms over `U` with the transformation `k`, and their transforms by
`k'⁻¹k` over `W` with the transformation `k'`, are frames of one pair on `X`. -/
theorem PairFrame.agreeOn_of_mem_carrier [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {m : ℕ} [NeZero m] {X : Finset (Site m)}
    {U W : Config N m} {k k' : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hU : EqOnBondsIn X (U.gauge k) (W.gauge k')) (hk : ∀ x ∈ X, (k' x)⁻¹ * k x ∈ G.carrier)
    (F : SecondEntryForms N m) :
    PairFrame.AgreeOn G X ⟨U, F.K, F.ψ, F.p, k⟩
      ⟨W, (F.gauge (k'⁻¹ * k)).K, (F.gauge (k'⁻¹ * k)).ψ, (F.gauge (k'⁻¹ * k)).p, k'⟩ where
  config μ x h₁ h₂ := hU (μ, x) (mem_bondsIn.2 ⟨h₁, h₂⟩)
  p μ x _ _ := by simp [AdF1, ← Ad_mul]
  ψ x _ := by simp [AdF0, ← Ad_mul]
  K μ ν x _ _ _ _ := by simp [AdF2, ← Ad_mul]
  mem_complexified x hx := G.carrier_le_complexified (hk x hx)
  norm_Ad_le x hx Z := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hk x hx))]
    linarith [norm_nonneg Z]

section Decay

variable {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R}

/-- The bound of the decay may be enlarged. -/
theorem DomainSeq.DecaysFrom.mono_const {𝒩 : Finset (Site C.size)}
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} {β δ ρ ρ' : ℝ}
    {f : Form1 N (SequenceAverages.N0 D.toSeqDom)} (h : D.DecaysFrom 𝒩 U β δ ρ f) (hρ : ρ ≤ ρ') :
    D.DecaysFrom 𝒩 U β δ ρ' f := fun y t ht ↦
  (h y t ht).trans (mul_le_mul_of_nonneg_right hρ (Real.exp_nonneg _))

end Decay

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} [NeZero N]

namespace AreSmallOld

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y B : Finset (C.pi n ℓ.ord_le).Idx} {θ θ₁ : Site C.size → ℝ} {V U : Config N C.size}
  {A J J₂ : Form1 N C.size} {F₀ : SecondEntryForms N C.size}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {γ' κ : ℝ} {eW : ℕ} {hw : eW ≤ C.eM}
  {hG : G.LieInput}
  {ΩD} {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ ΩD}
  {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}

omit [NeZero N] in
/-- A frame of the source at a pair on the cubes of `Y` is one at every pair which is equal to it
there. -/
theorem IsSourceFrame.congr_pair {U' W : Config N C.size} {J' JW : Form1 N C.size}
    (hS : h𝒳.IsSourceFrame 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) U J k U' J')
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) W U)
    (hJ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y), JW b.1 b.2 = J b.1 b.2) :
    h𝒳.IsSourceFrame 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) W JW k U' J' where
  config_eq x hx h9 b hb := (hU b (bondsIn_mono
    (h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY (mem_inter.2 ⟨hx, h9⟩)) hb)).trans
      (hS.config_eq x hx h9 b hb)
  entry_eq x hx h9 μ := (hJ (μ, x) (innerBondsIn_mono ((siteNbhd_mono subset_rfl
    (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))).trans
      (h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY (mem_inter.2 ⟨hx, h9⟩)))
        (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))).trans (hS.entry_eq x hx h9 μ)
  mem_lieCStabilizer := hS.mem_lieCStabilizer
  chart := hS.chart

/-- **The source term of the third field decays from `N_𝒲`** (Core, the proof of
`lem:cut-source-size`, "The bound"), if the pair is the transform by `k` of the pair `𝒫'₂` in the
frame of the source and the forms of `𝔧'` (`cutSourceForms`) have numbers of at most `γ'` in the
units of the old sequence.  The field is formed in a frame `F` of the pair with `F⁻¹k` in `G`. -/
theorem IsSourceFrame.decaysFrom_cubeForce [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (he : 1 ≤ 𝔟.eMc) (hwM : 3 * C.L ^ eW ≤ C.M) (hE : E.ReadsCurrent)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hB : B ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
      (ℓ.labelFieldCentre 𝒳 Y) s F B) (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    (hS : h𝒳.IsSourceFrame 𝔟 hL
      ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)) U J k
        (expMul (C.spacing 0 : ℂ) A V) fun μ x ↦
          (θ x : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x +
            (1 - θ x : ℂ) • J₂ μ x)
    (hU : EqOnBondsIn
      ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s))
        F.pairConfig ((expMul (C.spacing 0 : ℂ) A V).gauge k))
    (hk : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s),
      (F.gauge x)⁻¹ * k x ∈ G.carrier) (hγ' : 0 ≤ γ')
    (hs : (h𝒳.cutSourceForms 𝔟 hL
        ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s))
          θ θ₁ V A J₂ F₀).IsOfUnitSizeOn (h𝒳.chainOldSeq hL) (expMul (C.spacing 0 : ℂ) A V)
      ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s))
        E.β γ')
    (hD : ∀ x ∈ ℓ.cutSourceNbhd P 𝒳, (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
      (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ ΩD := by
        exact fun _ _ ↦ Set.mem_univ _) :
    (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
      (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * γ')
      ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F
        (h𝒳.pairSource 𝔟 hL θ θ₁ U J)) := by
  set X := (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)
  set H := h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F₀
  have hF := PairFrame.agreeOn_of_mem_carrier hU.symm hk H
  have hcfg : EqOnBondsIn X ((expMul (C.spacing 0 : ℂ) A V).gauge (F.gauge⁻¹ * k)) F.config := by
    intro b hb
    have h := hU b hb
    simp only [PairFrame.pairConfig, Config.gauge, Pi.mul_apply, Pi.inv_apply] at h ⊢
    rw [mul_inv_rev, inv_inv]
    calc _ = (F.gauge b.2)⁻¹ * (k b.2 * expMul (C.spacing 0 : ℂ) A V b.1 b.2 *
          (k (b.2 + unit _ b.1))⁻¹) * F.gauge (b.2 + unit _ b.1) := by group
      _ = _ := by rw [← h]; group
  refine h𝒳.decaysFrom_cubeForce_cutSourceNbhd hL hw hwM hE hY hB h
    (H := H.gauge (F.gauge⁻¹ * k)) hγ' (fun b hb ↦ ?_) (((hs.gauge fun x hx ↦
      G.unitary _ (hk x hx)).congr hcfg).of_Ω_subset E.hβ h𝒳.Ω_subset_chainOldΩ)
        (fun x _ hx ↦ ?_) hD
  · obtain ⟨hx, -⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    have h₁ := hF.pairEntry_eq (C.spacing 0 : ℂ) hb
    simp only [PairFrame.pairEntry, AdF1] at h₁
    rw [AdF1, hS.pairSource_apply hθ he hx, secondEntry_cutSourceForms (F := F₀) hb]
    refine (congrArg (Ad _) h₁).trans ?_
    rw [Pi.inv_apply, ← Ad_mul, inv_mul_cancel, Ad_one]
  · obtain ⟨h₁, h₂, h₃⟩ := cutSourceForms_eq_zero (h𝒳 := h𝒳) (hL := hL) (X := X) (V := V) (A := A)
      (J₂ := J₂) (F := F₀) he hθ hx
    refine ⟨fun μ ν ↦ ?_, ?_, fun μ ↦ ?_⟩
    · rw [SecondEntryForms.gauge_K, AdF2, h₁, Ad, mul_zero, zero_mul]
    · rw [SecondEntryForms.gauge_ψ, AdF0, h₂, Ad, mul_zero, zero_mul]
    · rw [SecondEntryForms.gauge_p, AdF1, h₃, Ad, mul_zero, zero_mul]

end AreSmallOld

/-! ### The lemma -/

/-- **The source of the third field, at a frame of the source** (Core `lem:cut-source-size`, whose
form is `exists_decaysFrom_cutSource`): there are `C₃₉` and `a > 0`, which depend on `L`, `G` and on
the numbers `C₁₉`, `c_□` of `prop:parameter-field` only, such that `eq:cut-source-supposition` holds
with `Σ = C₃₉ e^{112κ₁}(α₀ + r + γ_c)` under the suppositions (a), (b), (c) of the lemma
(`AreSmallOld.IsCutSourceData`) for `r ≤ a`.

The pair at which the field is formed is the transform by `k` of the pair in the frame of (b), (c)
(`AreSmallOld.IsSourceFrame`), and `prop:parameter-field` applies at the frame `F` of the field,
which is (d). -/
theorem exists_decaysFrom_cubeForce_pairSource (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) {C₁₉ : ℝ} (hC₁₉ : 0 ≤ C₁₉)
    (cs : ℝ) :
    ∃ C₃₉ ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y B : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G}
      {hL : 28 ≤ C.L} (_ : C.L = L) (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (_ : B ⊆ Y)
      -- the families of walk terms of the sequence of the label
      {eW : ℕ} {hw : eW ≤ C.eM} (_ : eW ≤ 𝔟.eMc) {hG : G.LieInput} {κ β : ℝ} (_ : 0 ≤ κ)
      {ΩD} {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ ΩD}
      (_ : E.ReadsCurrent) (_ : E.C₁₉ ≤ C₁₉) (_ : E.ccube ≤ cs) (_ : E.β = β) (_ : β ≤ 1)
      -- (a), (b), (c)
      {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ : Form1 N C.size}
      {F₀ : SecondEntryForms N C.size} {α₀ r γc : ℝ} (_ : 0 ≤ α₀) (_ : 0 ≤ r) (_ : 0 ≤ γc)
      (_ : r ≤ a) (_ : h𝒳.IsCutSourceData 𝔟 hL Y θ θ₁ V A J₂ F₀ β α₀ r γc)
      -- (d), at a frame `F` of the pair of the field
      {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
      (_ : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
        (ℓ.labelFieldCentre 𝒳 Y) s F B)
      -- the pair is the transform by `k` of the pair in the frame of (b), (c)
      {U : Config N C.size} {J : Form1 N C.size}
      {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      (_ : h𝒳.IsSourceFrame 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) U J k
        (expMul (C.spacing 0 : ℂ) A V) fun μ x ↦
          (θ x : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x +
            (1 - θ x : ℂ) • J₂ μ x)
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) F.pairConfig
        ((expMul (C.spacing 0 : ℂ) A V).gauge k))
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y, (F.gauge x)⁻¹ * k x ∈ G.carrier)
      -- the Dirichlet domain of the families contains `N_𝒲`
      (_ : ∀ x ∈ ℓ.cutSourceNbhd P 𝒳, (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
        (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ ΩD := by
          exact fun _ _ ↦ Set.mem_univ _),
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
        (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
        (C₃₉ * Real.exp (112 * κ) * (α₀ + r + γc))
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F
          (h𝒳.pairSource 𝔟 hL θ θ₁ U J)) := by
  obtain ⟨Cμ, hCμ, r₀, hr₀, hμ⟩ := exists_hasLiftEstimate G L
  obtain ⟨a, ha, hsize⟩ := exists_isOfUnitSizeOn_cutSourceForms G hL₃
  have hc₀ : 0 ≤ cutSourceFormsConst N L Cμ := by unfold cutSourceFormsConst; positivity
  refine ⟨C₁₉ * ((5 + 2 * Real.exp (16 * (L : ℝ) ^ 2 * cs)) * (L : ℝ) ^ 2 * L) *
    cutSourceFormsConst N L Cμ, by positivity, min a r₀, lt_min ha hr₀, ?_⟩
  intro C n ℓ P 𝒳 Y B h𝒳 𝔟 hL hCL he hY hB eW hw hwc hG κ β hκ ΩD E hE hE₁₉ hEc hEβ hβ₁ θ θ₁ V A J₂
    F₀ α₀ r γc hα hr hγ hra H s F h U J k hS hU hk hD
  subst hEβ
  have hsub : (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s) ⊆
      (C.pi n ℓ.ord_le).unionSites Y :=
    CubeGrid.unionSites_mono (h.parameters.fieldCubes_subset.trans
      (union_subset inter_subset_left hB))
  have hwM : 3 * C.L ^ eW ≤ C.M := by
    have hc := 𝔟.eMc_add_two_le
    calc 3 * C.L ^ eW ≤ C.L * C.L ^ eW := Nat.mul_le_mul_right _ (by omega)
      _ = C.L ^ (eW + 1) := (pow_succ' _ _).symm
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by omega)
  have hS₀ : 0 ≤ α₀ + r + γc := by positivity
  refine (AreSmallOld.IsSourceFrame.decaysFrom_cubeForce he hwM hE hY hB h H.isChainCut
    (hS.mono hsub) (hU.mono hsub) (fun x hx ↦ hk x (hsub hx)) (mul_nonneg hc₀ hS₀)
      (hsize hμ hCμ hCL he hY hsub E.hβ hβ₁ hα hr hγ (hra.trans (min_le_left _ _))
        (hra.trans (min_le_right _ _)) H) hD).mono_const ?_
  have hconst : E.sourceConst ≤
      C₁₉ * ((5 + 2 * Real.exp (16 * (L : ℝ) ^ 2 * cs)) * (L : ℝ) ^ 2 * L) := by
    have hTL : ((ℓ.toDomainSeq.reblock eW hw).toSeqDom.L : ℝ) = L := congrArg Nat.cast hCL
    have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
    have hLβ : (L : ℝ) ^ E.β ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL₁ hβ₁
    unfold ParameterFamilies.sourceConst
    rw [hTL]
    gcongr
  calc E.sourceConst * Real.exp (16 * κ) * (cutSourceFormsConst N L Cμ * (α₀ + r + γc))
      ≤ C₁₉ * ((5 + 2 * Real.exp (16 * (L : ℝ) ^ 2 * cs)) * (L : ℝ) ^ 2 * L) *
          Real.exp (112 * κ) * (cutSourceFormsConst N L Cμ * (α₀ + r + γc)) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **The source of the third field** (Core `lem:cut-source-size`).  There are `C₃₉` and `a > 0`,
which depend on `L`, `G`, on the numbers `C₁₉`, `c_□` of `prop:parameter-field` and on the bound `K`
of `𝗄₂` only, such that under the suppositions (a), (b) with `r ≤ a`, (c) and (d) the source term
`𝔣' = Ad_{𝗄₂}⁻¹G̃(s₁)𝔧` of the third field satisfies `eq:cut-source-supposition` with
`Σ = C₃₉ e^{112κ₁}(α₀ + r + γ_c)`:

`‖𝔣'‖_{y,β} ≤ Σ e^{-δ₅ d(y, N_𝒲)}`.

* (a), (b), (c) are `AreSmallOld.IsCutSourceData`, for the pair `𝒫'₂` with the configuration
  `𝖢'₂ = e^{ia₀𝔞''}V` and the second entry `θJ' + (1 - θ)𝕁'₂`, where `J'` is the current of `𝖢'₂`.
* `𝒫₂` is the transform of `𝒫'₂` by `k = 𝗄₂`, which preserves `𝔤ᶜ` and has `‖k‖ ‖k⁻¹‖ ≤ K` on `Y₂`.
  In the Core the bound is that of the proof of `lem:boundary-field-third`, with `K = 16`.
* (d) is `DomainSeq.IsCubeFieldDefined` at a frame `F` of the pair `𝒫₂`, whose transformation is
  `𝗄₂` up to one with values in `G`.  It is supplied by `lem:glued-admissible`. -/
theorem exists_decaysFrom_cutSource (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) {C₁₉ : ℝ} (hC₁₉ : 0 ≤ C₁₉) (cs : ℝ) {K : ℝ}
    (hK : 1 ≤ K) :
    ∃ C₃₉ ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y₂ B : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G}
      {hL : 28 ≤ C.L} (_ : C.L = L) (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) (_ : B ⊆ Y₂)
      -- the families of walk terms of the sequence of the label
      {eW : ℕ} {hw : eW ≤ C.eM} (_ : eW ≤ 𝔟.eMc) {hG : G.LieInput} {κ β : ℝ} (_ : 0 ≤ κ)
      {ΩD} {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ ΩD}
      (_ : E.ReadsCurrent) (_ : E.C₁₉ ≤ C₁₉) (_ : E.ccube ≤ cs) (_ : E.β = β) (_ : β ≤ 1)
      -- (a), (b), (c)
      {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ : Form1 N C.size}
      {F₀ : SecondEntryForms N C.size} {α₀ r γc : ℝ} (_ : 0 ≤ α₀) (_ : 0 ≤ r) (_ : 0 ≤ γc)
      (_ : r ≤ a) (_ : h𝒳.IsCutSourceData 𝔟 hL Y₂ θ θ₁ V A J₂ F₀ β α₀ r γc)
      -- (d), at a frame `F` of the pair of the field
      {s₁ : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
      (_ : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
        (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F B)
      -- the pair `𝒫₂` is the transform by `k` of the pair in the frame of (b), (c)
      {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, k x ∈ G.lieCStabilizer)
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, ‖(k x : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(((k x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ K)
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂) F.pairConfig
        ((expMul (C.spacing 0 : ℂ) A V).gauge k))
      (_ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂),
        F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad (k b.2)
          ((θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1 b.2 +
            (1 - θ b.2 : ℂ) • J₂ b.1 b.2))
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, (F.gauge x)⁻¹ * k x ∈ G.carrier)
      -- the Dirichlet domain of the families contains `N_𝒲`
      (_ : ∀ x ∈ ℓ.cutSourceNbhd P 𝒳, (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
        (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ ΩD := by
          exact fun _ _ ↦ Set.mem_univ _),
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
        (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
        (C₃₉ * Real.exp (112 * κ) * (α₀ + r + γc))
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F
          (h𝒳.pairSource 𝔟 hL θ θ₁ F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := by
  obtain ⟨C₃₉, hC₃₉, a, ha, hdecay⟩ := exists_decaysFrom_cubeForce_pairSource G hL₃ hC₁₉ cs
  obtain ⟨a', ha', hchart⟩ := exists_hasGaugeCharts G hL₃ hK
  refine ⟨C₃₉, hC₃₉, min a a', lt_min ha ha', ?_⟩
  intro C n ℓ P 𝒳 Y₂ B h𝒳 𝔟 hL hCL he hY hB eW hw hwc hG κ β hκ ΩD E hE hE₁₉ hEc hEβ hβ₁ θ θ₁ V A J₂
    F₀ α₀ r γc hα hr hγ hra H s₁ F h k hk hkn hU hJ hgauge hD
  refine hdecay hCL he hY hB hwc hκ hE hE₁₉ hEc hEβ hβ₁ hα hr hγ (hra.trans (min_le_left _ _)) H h
    (H.isSurfaceMove.isSourceFrame he hY hr (hCL ▸ hchart) ha'.le (hra.trans (min_le_right _ _)) hU
      (fun x hx μ ↦ hJ (μ, x) (innerBondsIn_mono ((siteNbhd_mono subset_rfl
        (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))).trans
          (h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY hx))
            (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))) hk fun x hx _ ↦ hkn x hx)
    hU hgauge hD

/-- **The source of the third field at the pair `𝒫₂`** (Core `lem:cut-source-size`, in the setting
of `lem:boundary-field-third`), with the source `𝔧` of `eq:cut-source` formed with the functions
`θ`, `θ₁` of `def:chain-fields`.  There are `C₃₉` and `a > 0`, which depend on `L`, `G` and
on the numbers `C₁₉`, `c_□` of `prop:parameter-field` only, such that for `M_c = L^{eMc}` beyond a
number `eq:cut-source-supposition` holds with
`Σ = C₃₉ e^{112κ₁}(α₀ + r + γ_c)`, `r = 2K(s_h + ς a_h/a_n) ≤ a` and `γ_c = K(γ₀ + s₂)`.

* (a) is the conclusion of `lem:inner-regular`: the field `U₂`, which is `1` off `𝒲₂`, is regular
  for the old sequence with the bound `α₀`.
* (b) and (c) are the conclusions of `lem:second-pair-frame` with the constant `K`
  (`AreSmallOld.IsSecondPairFrame`), for forms `F₀` of the current of the base with numbers of at
  most `γ₀`; the second configuration is `c₂ = W₂^{k₂}`, with `k₂ = ṽ` at the sites next to `𝒲₂`
  (`AreSmallOld.secondGauge_eq_secondFrameGauge`) and `‖k₂‖‖k₂⁻¹‖ ≤ 16`.
* (d) is `DomainSeq.IsCubeFieldDefined` at a frame `F` of the pair `𝒫₂` in `Y₂`, whose
  transformation is `𝗄₂` up to one with values in `G`. -/
theorem exists_decaysFrom_cubeForce_smoothPairSource (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) {C₁₉ : ℝ} (hC₁₉ : 0 ≤ C₁₉)
    (cs : ℝ) :
    ∃ C₃₉ ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ eMc in Filter.atTop, ∀ {C : CubeSystem} {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y₂ B' : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} (_ : C.L = L) (_ : 𝔫.toBoundaryParams.eMc = eMc)
      (_ : 4 ≤ 𝔫.toBoundaryParams.M₁) (_ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) (_ : B' ⊆ Y₂)
      -- the families of walk terms of the sequence of the label
      {eW : ℕ} {hw : eW ≤ C.eM} (_ : eW ≤ eMc) {hG : G.LieInput} {κ β : ℝ} (_ : 0 ≤ κ)
      {ΩD} {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ ΩD}
      (_ : E.ReadsCurrent) (_ : E.C₁₉ ≤ C₁₉) (_ : E.ccube ≤ cs) (_ : E.β = β) (_ : β ≤ 1)
      -- (a)
      {U₂ : GField G C.size} {α₀ : ℝ} (_ : 0 ≤ α₀)
      (_ : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), U₂ b.1 b.2 = 1)
      (_ : SupportField.restrict univ U₂ ∈
        regularFields (h𝒳.chainOldSeq hL) univ 𝔫.cubeTest.hG α₀)
      -- (b), (c)
      {U : GField G C.size} {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {A y : Form1 N C.size} {θ' : Site C.size → ℝ} {B : FlowBase N C.toScales}
      {K t τ₀ ς s₂ sh : ℝ} (_ : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh)
      {b tΛ : ℝ} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      (_ : ℓ.IsSecondBoxes P 𝒳 Y₂ b tΛ U.toConfig h₀ v A)
      (_ : 0 ≤ K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))
      (_ : 2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))) ≤ a)
      {F₀ : SecondEntryForms N C.size} {γ₀ : ℝ} (_ : 0 ≤ K * (γ₀ + s₂))
      (_ : F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2)
      (_ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y β γ₀)
      -- the second configuration `c₂` with its current, and its transformation `k₂`
      {c₂ : Config N C.size} {J₂ : Form1 N C.size}
      (_ : EqOnBondsIn
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y c₂
          ((expMul (C.spacing 0 : ℂ) y B.config).gauge k))
      (_ : ∀ b ∈ innerBondsIn
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
          J₂ b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂ b.1 b.2)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 → k x = ℓ.secondFrameGauge P 𝒳 Y₂ v x)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        k x ∈ G.lieCStabilizer)
      (_ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        ‖(k x : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(((k x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 16)
      -- (d), at a frame `F` of the pair `𝒫₂`
      {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
      (_ : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
        (ℓ.labelFieldCentre 𝒳 Y₂) s F B')
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂) F.pairConfig
        (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂.toConfig))
      (_ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂),
        F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
          ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
            (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc (11 / 2)) c₂ U₂.toConfig J₂
              b.1 b.2)
      (_ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂,
        (F.gauge x)⁻¹ * ℓ.surfaceGauge P 𝒳 Y₂ v k x ∈ G.carrier)
      -- the Dirichlet domain of the families contains `N_𝒲`
      (_ : ∀ x ∈ ℓ.cutSourceNbhd P.toOperationParams 𝒳, (ℓ.toDomainSeq.reblock eW hw).toSeqDom.ef
        (x.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) ∈ ΩD := by
          exact fun _ _ ↦ Set.mem_univ _),
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
        (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
        (C₃₉ * Real.exp (112 * κ) *
          (α₀ + 2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))) + K * (γ₀ + s₂)))
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y₂) s F
          (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL F.pairConfig
            (F.pairEntry (C.spacing 0 : ℂ)))) := by
  obtain ⟨C₃₉, hC₃₉, a, ha, hdecay⟩ :=
    exists_decaysFrom_cubeForce_pairSource G hL₃ hC₁₉ cs
  obtain ⟨a', ha', hchart⟩ := exists_hasGaugeCharts G hL₃ (show (1 : ℝ) ≤ 16 by norm_num)
  obtain ⟨e₀, he₀⟩ := exists_le_eMc_abs_chainCutoff_sub_le
  refine ⟨C₃₉, hC₃₉, min a a', lt_min ha ha', Filter.eventually_atTop.2 ⟨e₀, ?_⟩⟩
  intro eMc heMc C n ℓ P 𝒳 Y₂ B' h𝒳 hL 𝔫 hCL hMc hM₁ hY hB' eW hw hwc hG κ β hκ ΩD E hE hE₁₉ hEc hEβ
    hβ₁ U₂ α₀ hα hU₂ hreg U v k A y θ' B K t τ₀ ς s₂ sh H b tΛ h₀ hbox hr hra F₀ γ₀ hγ hF₀ hs₀ c₂ J₂
    hc₂ hJ₂ hk hkG hkn s F h hU hJ hgauge hD
  subst hMc
  have hβ₀ : 0 ≤ β := hEβ ▸ E.hβ
  have hθ := isChainCut_chainCutoff (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳)
    (eMc := 𝔫.toBoundaryParams.eMc)
  have hV := AreSmallOld.isGField_surfaceField (θ' := θ') hbox (GField.isGField_toConfig U₂)
  have hU₂' : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), U₂.toConfig b.1 b.2 = 1 :=
    fun b hb ↦ by rw [GField.toConfig, hU₂ b hb]; rfl
  have hcur : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P.toOperationParams 𝒳 j), C.spacing j ^ 3 *
      ‖current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG U₂.toConfig b.1 b.2‖ ≤ α₀ := fun j b hb ↦ by
    have hj : j ≤ C.k := by
      by_contra h
      have hbj := (mem_bondsIn.1 hb).1
      rw [chainOldΩ_of_gt (ℓ.ord_le.trans_lt (not_le.1 h))] at hbj
      exact notMem_empty _ hbj
    rw [← le_div_iff₀' (pow_pos (C.spacing_pos j) 3)]
    exact ((restrict_mem_regularFields_iff U₂).1 hreg).2 j hj b (mem_innerBondsIn_univ b) hb
  have hdata := H.isCutSourceData hM₁ hY hV hU₂' hβ₀ hr hθ (chainCutoff_mem_Icc ℓ _ 𝒳 _ _)
    (chainCutoff_mem_Icc ℓ _ 𝒳 _ _) (he₀ C n ℓ _ 𝒳 _ _ heMc) hcur hF₀ hs₀
  have hframe := H.isSourceFrame hM₁ hY hV hU₂' hβ₀ hr hc₂ hk hbox.gauge_mem hkG hkn
    (hCL ▸ hchart) ha'.le (hra.trans (min_le_right _ _)) hθ hJ₂
  have hpair := H.eqOnBondsIn_gauge_surfaceGauge (U₂ := U₂.toConfig) hc₂ hk
  exact hdecay hCL 𝔫.one_le_eMc hY hB' hwc hκ hE hE₁₉ hEc hEβ hβ₁ hα
    (mul_nonneg zero_le_two hr) hγ (hra.trans (min_le_left _ _)) hdata h
      (hframe.congr_pair hY hU hJ) (fun b hb ↦ (hU b hb).trans (hpair b hb)) hgauge hD

end Label

end CoreLean.WilsonLoop
