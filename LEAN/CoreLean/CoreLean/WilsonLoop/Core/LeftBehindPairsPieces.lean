module

public import CoreLean.WilsonLoop.Core.ComponentInputsTail
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.LeftBehindPairs
public import CoreLean.WilsonLoop.Core.WilsonPartReal

/-!
# The pieces at the third pairs of the chains — Core `cor:left-behind-pairs`

The pieces `𝖥_{T;σ}` of the terms (K1), (K2) and (K4) which the components of an operation leave
behind are defined at the pairs over which their chains are formed, are holomorphic along the
families of these pairs, and have the bound of Core `lem:term-pieces`(iii).

## Main definitions

* `Label.pieceNumber`: the number `q = ∑_i (#σ_i + m_i°)` of the bound.
* `Label.LeftBehindEntries.IsReadAlong`: the chain is defined, and the entries read the parameters
  through its fields, along a family.

## Main statements

* `ParamExp.stagesCoeff_sub_const`: **a piece with `σ ≠ ∅` does not change if a function independent
  of the parameters is subtracted** (Core, the end of `lem:term-pieces`(iii)).
* `Label.LeftBehindEntries.IsThirdReading.pieceOf_term`: **Core `cor:left-behind-pairs` for the
  pieces of (K1) and (K2)**: holomorphic along the family, with the bound
  `‖T‖e^{-(κ₁ - 1)q}`; `.pieceOf_term_of_dist` is the case of a relic term, of which only the
  differences are bounded, and `.atBody` that of a term in the body of a component.
* `Label.LeftBehindEntries.HasThirdPairs.pieceOf_cubeAction`, `.bodyPieceOf_bodyFunction`: **the
  same for the pieces of (K4)**, those of the functions `T_Δ` and `T_X`.

## Implementation notes

* **Differences.**  All the statements come from one about a function `Φ` and a function `c` of the
  pair alone, with a bound of `Φ - c`, for `c = 0` or `σ ≠ ∅`.  For a relic term and for `T_X` the
  function `c` is the value at the parameters zero, as in Core `prop:r-local-terms`(iii).
* **The rate.**  It is `κ₁ - 1`, as in `lem:term-pieces`(iii): of `|s_i(Δ)| < e^{κ₁}` the Cauchy
  estimates lose `1` for each cube.
* **Hypotheses.**  The numbers `‖T‖` are not computed here: `prop:r-local-terms`(iii) gives them.

## References

* Core `cor:left-behind-pairs`, `lem:term-pieces`(iii), `prop:r-local-terms`(iii),
  `prop:membership-operation`, `def:left-behind`, `def:wilson-part`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### Subtraction of a constant -/

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {N : Finset ι} {r : ℝ}

/-- A coefficient with an outer parameter does not see a constant. -/
theorem outerCoeff_sub_const {σ : Finset ι} {f : (ι → ℂ) → E} {z : ι → ℂ} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hz : z ∈ ball (0 : ι → ℂ) r) (hσ : σ.Nonempty) (c : E) :
    outerCoeff N σ (fun s ↦ f s - c) z = outerCoeff N σ f z := by
  obtain ⟨Δ, hΔ⟩ := hσ
  have h := coeff_sub (σ := σ) (s := 0)
    ((analyticOnNhd_comp_piecewise_ball (N := N) hf hz).mono (unitBox_zero_subset_ball hr))
    (analyticOnNhd_const (v := c))
  rw [coeff_eq_zero_of_update hΔ (f := fun _ ↦ c) analyticOnNhd_const fun _ _ ↦ rfl, sub_zero] at h
  exact h

/-- **A piece with `σ ≠ ∅` does not change if a constant is subtracted** (Core
`lem:term-pieces`(iii): "the same proof applies to a difference from a function independent of the
parameters when some `σ_i` is nonempty"). -/
theorem stagesCoeff_sub_const {k : ℕ} {σ : Fin k → Finset ι} {f : (Fin k → ι → ℂ) → E} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hσ : ∃ j, (σ j).Nonempty) (c : E) :
    stagesCoeff N σ (fun t ↦ f t - c) = stagesCoeff N σ f := by
  induction k with
  | zero => exact hσ.choose.elim0
  | succ k ih =>
    have hfc : AnalyticOnNhd ℂ (fun t ↦ f t - c) (ball 0 r) := hf.sub analyticOnNhd_const
    rw [stagesCoeff_succ, stagesCoeff_succ]
    obtain h₀ | h₀ := (σ 0).eq_empty_or_nonempty
    · have hσ' : ∃ j, (Fin.tail σ j).Nonempty := by
        obtain ⟨j, hj⟩ := hσ
        induction j using Fin.cases with
        | zero => simp [h₀] at hj
        | succ j => exact ⟨j, hj⟩
      rw [← ih (analyticOnNhd_firstStage hr hf) hσ']
      simp only [h₀, outerCoeff, coeff_empty]
    · exact stagesCoeff_congr hr (analyticOnNhd_firstStage hr hfc) (analyticOnNhd_firstStage hr hf)
        fun t ht ↦ outerCoeff_sub_const hr (analyticOnNhd_comp_cons_right hf
          (admissibleParams_subset_ball (one_pos.trans hr) ht)) (one_mem_ball hr) h₀ c

end ParamExp

namespace WilsonLoop

open ParamExp

/-- **The bound of a piece by the number of its cubes, with a function subtracted** (Core
`lem:term-pieces`(iii)): it is enough to bound the difference from a constant `c` if `c = 0` or some
`σ_i` is nonempty. -/
theorem Cubes.ReadsActiveComponents.norm_stagesCoeff_le {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    {J : ι → Finset (Fin 4 → ZMod m)} {N U : Finset (Fin 4 → ZMod m)}
    {A σ : Fin 3 → Finset (Fin 4 → ZMod m)} {κ₁ F : ℝ}
    {f : (Fin 3 → (Fin 4 → ZMod m) → ℂ) → ℂ}
    (hf : ReadsActiveComponents N (fun _ ↦ U) A σ (Real.exp κ₁) f) (hκ : 1 ≤ κ₁)
    (hJ : ∀ x ∈ U, ∃ i, x ∈ J i) {c : ℂ} (hc : c = 0 ∨ ∃ j, (σ j).Nonempty)
    (hF : ∀ s ∈ admissibleParams N σ (Real.exp κ₁), ‖f s - c‖ ≤ F) :
    ‖stagesCoeff N σ f‖ ≤ F * Real.exp (-(κ₁ - 1) *
      ∑ j, (#(σ j) + joinNumber (wallGraph (ZMod m)) (besideSources J) N (σ j) : ℕ)) := by
  have hr : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (one_pos.trans_le hκ)
  have hsub : stagesCoeff N σ f = stagesCoeff N σ fun t ↦ f t - c := by
    obtain rfl | hσ := hc
    · simp only [sub_zero]
    · exact (stagesCoeff_sub_const hr hf.analyticOnNhd hσ c).symm
  rw [hsub]
  exact norm_stagesCoeff_le_exp_joinNumber (A := fun _ ↦ besideSources J) hκ
    (hf.analyticOnNhd.sub analyticOnNhd_const) hF fun j s hs S hS q hq hqS ↦ congrArg (· - c)
      (hf.dependsOnReached_besideSources hJ (one_pos.trans hr) j s hs S hS q hq hqS)

/-! ### The pieces along a family -/

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : Type*}

variable (ℓ) in
/-- **The number `q = ∑_{i ≤ 3} (#σ_i + m_i°)`** (Core `lem:term-pieces`(iii)): `m_i°` is the least
number of the inner cubes `I` which, with the cubes of `σ_i`, join each connected group of `σ_i` by
common walls to a cube beside a set `J_X`. -/
def pieceNumber (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (I : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) : ℕ :=
  ∑ j, (#(σ j) + joinNumber (wallGraph (ZMod _)) (Cubes.besideSources fun X : 𝒳 ↦
    (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior X.1)) I (σ j))

namespace LeftBehindEntries

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {κ : ℝ} {K V : Type*}

/-- **The chain is read along a family** with the parameters `U`, for `|s_i(Δ)| < r` (Core
`prop:chain-membership`(iii), `lem:term-pieces`(ii)): it is defined, and the frames and the boundary
fields of the entries read the parameters through its fields. -/
structure IsReadAlong (e : V → LeftBehindEntries N ℓ K) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟)
    (p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q) (𝒴 : ℓ.ChainRegions)
    (U : Set V) (r : ℝ) : Prop where
  /-- The entries read the parameters through the fields of the chain. -/
  readsFields : ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) 𝒴
  /-- The chain is defined. -/
  isDefinedAt : ∀ z ∈ U, ∀ u ∈ ball 0 r, (e z).IsDefinedAt h𝒳 R s 𝒵 E (p z) 𝒴 (𝒴.parameters u)

variable [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : V → LeftBehindEntries N ℓ K} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}
  {p : V → ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {𝒴 : ℓ.ChainRegions}
  {U : Set V} {κ₁ F : ℝ} {t : V → (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} {D I X : Finset (C.pi n ℓ.ord_le).Idx}
  {Φ : V → ℓ.ChainRegions → ℓ.ChainParameters → ℂ} {c : V → ℂ}

/-- The expansion of a function of the argument at the third configuration: it is holomorphic along
the family, with the bound of `lem:term-pieces`(iii). -/
private theorem IsReadAlong.stagesCoeff (h : IsReadAlong e h𝒳 R s 𝒵 E p 𝒴 U (Real.exp κ₁))
    (hU : IsOpen U) (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ)
    (hA : 𝒴.IsReadOn 𝒳 A)
    (hΦ : AnalyticOnNhd ℂ (fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦
      Φ x.1 𝒴 (𝒴.parameters x.2)) (U ×ˢ ball 0 (Real.exp κ₁)))
    (hread : ∀ z ∈ U, ∀ 𝒴 t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t =
      h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t' → Φ z 𝒴 t = Φ z 𝒴 t')
    (hc : (∀ z, c z = 0) ∨ ∃ j, (σ j).Nonempty)
    (hF : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁), ‖Φ z 𝒴 (𝒴.parameters u) - c z‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ParamExp.stagesCoeff I σ fun u ↦ Φ z 𝒴 (𝒴.parameters u)) U ∧
      ∀ z ∈ U, ‖ParamExp.stagesCoeff I σ fun u ↦ Φ z 𝒴 (𝒴.parameters u)‖ ≤
        F * Real.exp (-(κ₁ - 1) * ℓ.pieceNumber 𝒳 I σ) := by
  have hr₀ := Real.exp_pos κ₁
  refine ⟨analyticOnNhd_stagesCoeff (Real.one_lt_exp_iff.2 (one_pos.trans_le hκ₁)) hU hΦ,
    fun z hz ↦ ?_⟩
  have hx : (e z).IsExpandedOn h𝒳 R s 𝒵 E (p z) 𝒴 I σ (Real.exp κ₁) (Φ z 𝒴) :=
    ⟨h.readsFields z hz, fun u hu ↦ h.isDefinedAt z hz u (admissibleParams_subset_ball hr₀ hu),
      fun u hu ↦ AnalyticAt.comp (g := fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦
        Φ x.1 𝒴 (𝒴.parameters x.2)) (f := fun u ↦ (z, u)) (hΦ _ ⟨hz, hu⟩)
          (analyticAt_const.prod analyticAt_id)⟩
  have hact := hx.readsActiveComponents (Φ := Φ z) hE hκ hA hr₀ (hread z hz 𝒴)
  exact hact.norm_stagesCoeff_le hκ₁ (fun x hx ↦
    let ⟨X, hX, hx⟩ := mem_biUnion.1 hx
    ⟨⟨X, hX⟩, hx⟩) (hc.imp_left fun h ↦ h z) fun u hu ↦
      hF z hz u (admissibleParams_subset_ball hr₀ hu)

/-- **The pieces of a function of the argument at the third configuration along a family** (Core
`lem:term-pieces`(iii)): if `Φ - c` is bounded by `F`, for a function `c` of the pair alone which is
zero unless `σ ≠ ∅`, they are holomorphic along the family and bounded by `Fe^{-(κ₁ - 1)q}`. -/
theorem IsReadAlong.pieceOf
    (h : IsReadAlong e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) U (Real.exp κ₁)) (hU : IsOpen U)
    (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (hΦ : AnalyticOnNhd ℂ (fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦
      Φ x.1 (ℓ.pieceRegions 𝒳 D σ) ((ℓ.pieceRegions 𝒳 D σ).parameters x.2))
        (U ×ˢ ball 0 (Real.exp κ₁)))
    (hread : ∀ z ∈ U, ∀ 𝒴 t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t =
      h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t' → Φ z 𝒴 t = Φ z 𝒴 t')
    (hc : (∀ z, c z = 0) ∨ ∃ j, (σ j).Nonempty)
    (hF : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖Φ z (ℓ.pieceRegions 𝒳 D σ) ((ℓ.pieceRegions 𝒳 D σ).parameters u) - c z‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 D σ (Φ z)) U ∧ ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 D σ (Φ z)‖ ≤
      F * Real.exp (-(κ₁ - 1) *
        ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ) :=
  h.stagesCoeff hU hκ₁ hE hκ (h𝒳.isReadOn_pieceRegions hR
    (by have := 𝔫.toBoundaryParams.eMc_add_two_le; omega) D σ) hΦ hread hc hF

/-- **The pieces on the body of a component along a family** (Core `def:wilson-part`, the last
paragraph, `lem:term-pieces`(iii)). -/
theorem IsReadAlong.bodyPieceOf
    (h : IsReadAlong e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) U (Real.exp κ₁)) (hU : IsOpen U)
    (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n) (hX : X ∈ 𝒳)
    (hΦ : AnalyticOnNhd ℂ (fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦
      Φ x.1 (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters x.2))
        (U ×ˢ ball 0 (Real.exp κ₁)))
    (hread : ∀ z ∈ U, ∀ 𝒴 t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t =
      h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 t' → Φ z 𝒴 t = Φ z 𝒴 t')
    (hc : (∀ z, c z = 0) ∨ ∃ j, (σ j).Nonempty)
    (hF : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖Φ z (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters u) - c z‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.bodyPieceOf 𝒳 X σ (Φ z)) U ∧
      ∀ z ∈ U, ‖ℓ.bodyPieceOf 𝒳 X σ (Φ z)‖ ≤
        F * Real.exp (-(κ₁ - 1) * ℓ.pieceNumber 𝒳 (univ.biUnion (ℓ.bodyInner 𝒳 X)) σ) :=
  h.stagesCoeff hU hκ₁ hE hκ (h𝒳.isReadOn_bodyPieceRegions hR hX σ) hΦ hread hc hF

/-! ### The terms (K1) and (K2) -/

section Terms

variable [FiniteDimensional ℂ V] {T : TermAction N C Q} {Dc : DensityCouplings N C}
  {i : TermIndex C} {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))}
  {𝔄 : Set (TermArgument N C.size Q)} {f : ScaleForms N C.size} {q : Q}
  {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}

/-- **Core `cor:left-behind-pairs` for the pieces of a term of (K1) or (K2) with bounded
differences**: for a relic term `B` is the bound `B₀𝒩` of `def:other-terms`(iii), and `σ ≠ ∅`
(`eq:kept-pieces`). -/
theorem IsThirdReading.pieceOf_term_of_dist
    (h : IsThirdReading e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) U (Real.exp κ₁) t T Dc i 𝒜 𝔄 f q)
    (hr : IsReadAlong e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) U (Real.exp κ₁)) (hU : IsOpen U)
    (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (hT : T.IsHolomorphicTermOn Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄)
    (hσ : ∃ j, (σ j).Nonempty)
    (hB : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (thirdArgument e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) t (z, u)) -
        T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (thirdArgument e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) t (z, 0))‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 D σ fun 𝒴 u ↦
        T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u)) U ∧
      ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 D σ fun 𝒴 u ↦ T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u)‖ ≤
        F * Real.exp (-(κ₁ - 1) *
          ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ) :=
  hr.pieceOf (c := fun z ↦ T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
      (thirdArgument e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) t (z, 0))) hU hκ₁ hE hκ hR
    (h.analyticOnNhd_termAt hU hT)
    (fun _ _ _ _ _ h ↦ congrArg (T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i) h) (.inr hσ)
    fun z hz u hu ↦ by
      have h₁ := h.termAt_thirdArgument (x := (z, u)) ⟨hz, hu⟩
      dsimp only at h₁
      rw [← h₁]
      exact hB z hz u hu

/-- **Core `cor:left-behind-pairs` for the pieces of a term of (K1) or (K2)**: if the term is
defined, holomorphic along the families and bounded by `B` on the set `𝔄` of arguments, its pieces
are defined at the pairs over which the chain is formed, holomorphic along their families, and
satisfy `|𝖥_{T;σ}| ≤ Be^{-(κ₁ - 1)q}` (`lem:term-pieces`(iii)). -/
theorem IsThirdReading.pieceOf_term {B : ℝ}
    (h : IsThirdReading e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) U (Real.exp κ₁) t T Dc i 𝒜 𝔄 f q)
    (hr : IsReadAlong e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ) U (Real.exp κ₁)) (hU : IsOpen U)
    (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (hT : T.IsHolomorphicTermOn Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄)
    (hB : ∀ A ∈ 𝔄, ‖T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i A‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 D σ fun 𝒴 u ↦
        T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u)) U ∧
      ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 D σ fun 𝒴 u ↦ T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
          (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u)‖ ≤
        B * Real.exp (-(κ₁ - 1) *
          ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ) :=
  hr.pieceOf (c := 0) hU hκ₁ hE hκ hR (h.analyticOnNhd_termAt hU hT)
    (fun _ _ _ _ _ h ↦ congrArg (T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i) h) (.inl fun _ ↦
      rfl) fun z hz u hu ↦ by simpa using h.norm_termAt_le hB (x := (z, u)) ⟨hz, hu⟩

/-- **Core `cor:left-behind-pairs` for a term of (K1) or (K2) in the body of a component `X`**: it
is not expanded, and read at the chain of the body with the parameters one. -/
theorem IsThirdReading.atBody {B : ℝ}
    (h : IsThirdReading e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X fun _ ↦ ∅) U (Real.exp κ₁) t T Dc i
      𝒜 𝔄 f q)
    (hr : IsReadAlong e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X fun _ ↦ ∅) U (Real.exp κ₁))
    (hU : IsOpen U) (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n)
    (hX : X ∈ 𝒳) (hT : T.IsHolomorphicTermOn Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 𝒜 i 𝔄)
    (hB : ∀ A ∈ 𝔄, ‖T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i A‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z ↦ T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) (ℓ.bodyRegions X) (ℓ.bodyOnes X))) U ∧
      ∀ z ∈ U, ‖T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) (ℓ.bodyRegions X) (ℓ.bodyOnes X))‖ ≤ B := by
  have key := hr.bodyPieceOf (c := 0) (Φ := fun z 𝒴 u ↦
      T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u)) hU hκ₁ hE hκ hR hX
    (h.analyticOnNhd_termAt hU hT)
    (fun _ _ _ _ _ h ↦ congrArg (T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i) h)
    (.inl fun _ ↦ rfl) fun z hz u hu ↦ by
      simpa using h.norm_termAt_le hB (x := (z, u)) ⟨hz, hu⟩
  simpa only [h𝒳.bodyPieceOf_empty hX, pieceNumber, card_empty, joinNumber_empty, add_zero,
    sum_const_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using key

end Terms

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The differences of a relic term** (Core `def:other-terms`(iii), "two values along a family of
the constructions differ by at most `B₀𝒩`"), at two arguments which a family of the class joins. -/
theorem _root_.CoreLean.WilsonLoop.TermAction.norm_termAt_relic_sub_le {T : TermAction N C Q}
    {Dc : DensityCouplings N C} {a : ℂ} {hG : G.LieInput} {ω : ℕ × Finset (Site C.size)}
    {hω : ω.1 ≤ C.k}
    {𝔙 : (X : Finset (C.pi ω.1 hω).Idx) → Set (PairOn N ((T.relic ω hω).term.support X))}
    {Ω : ℕ → Finset (Site C.size)} {ρ : BoundaryRadii} {geo : BoundaryGeometry (C.pi ω.1 hω)}
    {S : ℕ → Set (Fin 4 × Site C.size)} {𝒜 : Set (PolydiscFamily (PairOn N
      ((T.relic ω hω).term.support {(T.relic ω hω).cube}) ×
        (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin ω.1 → Form1 N C.size)))}
    {B₀ 𝒩 θa : ℝ} {anchors : Finset (Site C.size)}
    (h : (T.relic ω hω).term.IsRelicTerm G (T.relic ω hω).cube 𝔙 Ω ρ geo S 𝒜 B₀ 𝒩 anchors θa)
    {ψ : PolydiscFamily (PairOn N ((T.relic ω hω).term.support {(T.relic ω hω).cube}) ×
      (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin ω.1 → Form1 N C.size))} (hψ : ψ ∈ 𝒜)
    (hhol : ψ.IsHolomorphic ((T.relic ω hω).term.tripleEmbedding {(T.relic ω hω).cube}))
    {F : ScaleForms N C.size} {q : Q} (hmaps : Set.MapsTo ψ.toFun ψ.domain
      ((T.relic ω hω).term.domain {(T.relic ω hω).cube} F q))
    {A A' : TermArgument N C.size Q} (hA : T.argTriple ℓ (.relic ω hω) A ∈ ψ.toFun '' ψ.domain)
    (hA' : T.argTriple ℓ (.relic ω hω) A' ∈ ψ.toFun '' ψ.domain)
    (hf : A.fields = F ∧ A'.fields = F) (hq : A.pending = q ∧ A'.pending = q) :
    ‖T.termAt Dc ℓ a hG (.relic ω hω) A - T.termAt Dc ℓ a hG (.relic ω hω) A'‖ ≤ B₀ * 𝒩 := by
  obtain ⟨s, hs, hsA⟩ := hA
  obtain ⟨s', hs', hsA'⟩ := hA'
  obtain ⟨rfl, hf'⟩ := hf
  obtain ⟨rfl, hq'⟩ := hq
  have key := h.dist_le _ _ ψ hψ hhol hmaps s hs s' hs'
  rw [hsA, hsA'] at key
  simp only [TermAction.termAt, hf', hq']
  exact key

/-! ### The functions (K4) -/

section Action

variable [FiniteDimensional ℂ V] {j : ℕ} {S : Finset (Site C.size)} {r : ℝ}
  {Pp : PairSpaceParams N C G} {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii}
  {𝓚 : ConstructionClasses C G}

omit [FiniteDimensional ℂ V] in
/-- The third pairs make the chain one which is read along the family. -/
theorem HasThirdPairs.isReadAlong (h : HasThirdPairs e h𝒳 R s 𝒵 E p 𝒴 U r t j S Pp Ds Rr 𝓚)
    (hread : ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) 𝒴) :
    IsReadAlong e h𝒳 R s 𝒵 E p 𝒴 U r :=
  ⟨hread, h.isDefinedAt⟩

/-- **An action at the third configuration is holomorphic along the family and in the parameters**,
if its plaquettes lie in the set of the third pair (Core `cor:left-behind-pairs`, the functions of
(K4)): it is gauge invariant. -/
theorem HasThirdPairs.analyticOnNhd_weightedAction
    (h : HasThirdPairs e h𝒳 R s 𝒵 E p 𝒴 U r t j S Pp Ds Rr 𝓚) (hU : IsOpen U)
    (hG : G.carrier ≤ G.complexified) {w : Site C.size → ℝ}
    (hw : ∀ x, w x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ S) :
    AnalyticOnNhd ℂ (fun x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) ↦ weightedAction w
      (h𝒳.chainConfig hL 𝔫 R s 𝒵 E (e x.1) (p x.1) 𝒴 (𝒴.parameters x.2))) (U ×ˢ ball 0 r) := by
  have hO := hU.prod (isOpen_ball (x := (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)) (ε := r))
  refine ((PairOn.holomorphicOn_weightedAction (G := G) (D := Set.univ) w).analyticOnNhd_comp hO
    h.analyticOnNhd.differentiableOn fun x hx ↦
      ⟨trivial, memComplexified_of_mem_operationChainPairs hG (h.mem x hx)⟩).congr hO fun x _ ↦ ?_
  refine Eq.trans ?_ (weightedAction_gauge w _ (t x.1 x.2))
  exact weightedAction_congr_of_bondsIn (X := S)
    (fun b hb ↦ PairOn.toConfig_of_mem _ (b := b) hb) hw

/-- **Core `cor:left-behind-pairs` for the pieces of the function `T_Δ` of (K4)** of a cube `Δ` of
`π_n`, which has the reading set `Δ^∼` and is read at the scale `n`, if it is bounded by `F` on the
polydisc. -/
theorem HasThirdPairs.pieceOf_cubeAction {φ : ℕ → Site C.size → ℝ} {Δ : (C.pi n ℓ.ord_le).Idx}
    (h : HasThirdPairs e h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ) U (Real.exp κ₁) t n
      ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge {Δ})) Pp Ds Rr 𝓚)
    (hread : ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z)
      (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ))
    (hU : IsOpen U) (hG : G.carrier ≤ G.complexified) (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources)
    (hκ : 0 < κ) (hR : 4 < C.R n)
    (hF : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁), ‖h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E (e z) (p z) Δ
      (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ)
        ((ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ).parameters u)‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ
        (h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E (e z) (p z) Δ)) U ∧
      ∀ z ∈ U, ‖ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ
          (h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E (e z) (p z) Δ)‖ ≤
        F * Real.exp (-(κ₁ - 1) *
          ℓ.pieceNumber 𝒳 (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ) := by
  refine (h.isReadAlong hread).pieceOf
    (Φ := fun z ↦ h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E (e z) (p z) Δ) (c := 0) hU hκ₁ hE hκ hR
    (h.analyticOnNhd_weightedAction hU hG fun x hx μ ν hμν ↦ ?_).neg
    (fun z _ 𝒴 u u' hu ↦ ?_) (.inl fun _ ↦ rfl) fun z hz u hu ↦ by simpa using hF z hz u hu
  · have hxΔ : x ∈ (C.pi n ℓ.ord_le).unionSites {Δ} := by
      rw [CubeGrid.unionSites_singleton]
      by_contra hxΔ
      exact hx (Set.indicator_of_notMem (by simpa using hxΔ) _)
    refine (plaqCorners_subset_siteNbhd hμν.ne hxΔ (mem_plaqCorners_self _ _ _)).trans ?_
    rw [← Cubes.enlargeIter_one, ← CubeGrid.enlargeSites_unionSites]
    refine (siteNbhd_mono subset_rfl ?_).trans (CubeGrid.siteNbhd_subset_enlargeSites _ 1 _)
    rw [mul_one]
    exact (C.pi n ℓ.ord_le).side_pos
  · exact congrArg (fun U ↦ -weightedAction _ U) (congrArg TermArgument.config hu)

/-- **Core `cor:left-behind-pairs` for the pieces of the function `T_X` of (K4)** of a component
`X`: the sum of the old terms `𝒯` in the body of `X` and of the first summand of the Wilson part.
The hypothesis `hF` is the bound on differences of `prop:r-local-terms`(iii), and `σ ≠ ∅`. -/
theorem HasThirdPairs.bodyPieceOf_bodyFunction {φ : ℕ → Site C.size → ℝ}
    {T : TermAction N C Q} {Dc : DensityCouplings N C} {𝒯 : Finset (TermIndex C)}
    {𝒜 : TermIndex C → Set (PolydiscFamily (TermArgument N C.size Q))}
    {𝔄 : TermIndex C → Set (TermArgument N C.size Q)} {f : ScaleForms N C.size} {q : Q}
    {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    (h : HasThirdPairs e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) U (Real.exp κ₁) t n
      (ℓ.bodyDomain X 0) Pp Ds Rr 𝓚)
    (hi : ∀ i ∈ 𝒯, IsThirdReading e h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) U (Real.exp κ₁) t T Dc
      i (𝒜 i) (𝔄 i) f q)
    (hT : ∀ i ∈ 𝒯,
      T.IsHolomorphicTermOn Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓 (𝒜 i) i (𝔄 i))
    (hread : ∀ z ∈ U, (e z).ReadsFields h𝒳 R s 𝒵 E (p z) (ℓ.bodyPieceRegions 𝒳 X σ))
    (hU : IsOpen U) (hG : G.carrier ≤ G.complexified) (hκ₁ : 1 ≤ κ₁) (hE : E.label.HasLocalSources)
    (hκ : 0 < κ) (hR : 4 < C.R n) (hX : X ∈ 𝒳) (hσ : ∃ j, (σ j).Nonempty)
    {Φ : V → ℓ.ChainRegions → ℓ.ChainParameters → ℂ}
    (hΦ : ∀ z 𝒴 u, Φ z 𝒴 u = ∑ i ∈ 𝒯, T.termAt Dc ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
      (h𝒳.chainArgument hL 𝔫 R s 𝒵 E (e z) (p z) 𝒴 u) +
        h𝒳.innerAction hL 𝔫 R s φ 𝒵 E (e z) (p z) X 𝒴 u)
    (hF : ∀ z ∈ U, ∀ u ∈ ball 0 (Real.exp κ₁),
      ‖Φ z (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters u) -
        Φ z (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters 0)‖ ≤ F) :
    AnalyticOnNhd ℂ (fun z ↦ ℓ.bodyPieceOf 𝒳 X σ (Φ z)) U ∧
      ∀ z ∈ U, ‖ℓ.bodyPieceOf 𝒳 X σ (Φ z)‖ ≤
        F * Real.exp (-(κ₁ - 1) * ℓ.pieceNumber 𝒳 (univ.biUnion (ℓ.bodyInner 𝒳 X)) σ) := by
  refine (h.isReadAlong hread).bodyPieceOf hU hκ₁ hE hκ hR hX ?_ (fun z _ 𝒴 u u' hu ↦ ?_) (.inr hσ)
    hF
  · simp only [hΦ]
    refine (Finset.analyticOnNhd_fun_sum _ fun i hi' ↦
      (hi i hi').analyticOnNhd_termAt hU (hT i hi')).add
        (h.analyticOnNhd_weightedAction hU hG fun x hx μ ν hμν ↦ ?_).neg
    by_contra hxX
    refine hx (Set.indicator_of_notMem (fun hx' ↦ hxX ?_) _)
    exact plaqCorners_subset_bodyDomain (mem_coe.1 hx') hμν.ne
  · rw [hΦ, hΦ, hu]
    exact congrArg (_ + ·) (congrArg (fun U ↦ -weightedAction _ U) (congrArg TermArgument.config
hu))

end Action

end LeftBehindEntries

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {φ : ℕ → Site C.size → ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {𝒟 : FieldDomains C}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {K : Type*} {e e' : LeftBehindEntries N ℓ K}
  {p p' : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {T T' : TermAction N C Q}
  {D : DensityCouplings N C} {ℓ' : Label C n}
  {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)} {a₀ : K}
  {𝔥 : C.HistorySlot n ℓ.ord_le → K} {w : ℕ} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝔳 𝔳' : ℓ.LeftBehindValues (TermIndex C)}

/-- **The function `T_X` of `def:left-behind`** is that of
`Label.LeftBehindEntries.HasThirdPairs.bodyPieceOf_bodyFunction`: the terms in the body of `X` do
not depend on the entries and the point. -/
theorem bodyFunction_leftBehindValues
    (h𝔳 : 𝔳 = h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁)
    (h𝔳' : 𝔳' = h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e' p' T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒴 : ℓ.ChainRegions) (u : ℓ.ChainParameters) :
    𝔳.bodyFunction X 𝒴 u = ∑ i ∈ 𝔳'.inBody X, T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
      (h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 u) + h𝒳.innerAction hL 𝔫 R s φ 𝒵 E e p X 𝒴 u := by
  have h₁ : 𝔳.inBody X = 𝔳'.inBody X := by
    have hb : 𝔳.both = 𝔳'.both := by subst h𝔳 h𝔳'; rfl
    have ho : 𝔳.oldOnly = 𝔳'.oldOnly := by subst h𝔳 h𝔳'; rfl
    have hr : 𝔳.reading = 𝔳'.reading := by subst h𝔳 h𝔳'; rfl
    simp only [LeftBehindValues.inBody, hb, ho, hr]
  rw [← h₁, LeftBehindValues.bodyFunction, h𝔳]
  simp only [leftBehindValues]

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
