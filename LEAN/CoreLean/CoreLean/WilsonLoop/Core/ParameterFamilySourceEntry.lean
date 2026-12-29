module

public import CoreLean.WilsonLoop.Core.ParameterFamilySecondEntry

/-!
# The function with a source reads the second entry of a quadruple, and not its forms

The third field of the chain is the function `𝓗_𝔧(s; 𝔟)` with a source `𝔧` (Core,
`def:chain-fields`).  Like the function `𝓗°(s; 𝔟)` of the first two fields it reads the pair
`(U, 𝐉)`, and not the divergence form in which `𝐉` is given (`lem:second-entry`(i)).

## Main statements

* `ParameterFamilies.IsPairFunction.operators_eq`: the operators with parameters are the same at two
  quadruples of one pair.
* `ParameterFamilies.IsPairFunction.sourceSolution_eq`: the function `𝓗_𝔧(s; 𝔟)` is the same at two
  quadruples of one pair on `Y(σ)`.
* `ParameterFamilies.IsPairFunction.framedSourceSolution_eq`: the same in two frames of one pair
  whose transition has values in `G`.

## References

* Core `lem:second-entry`(i), `eq:same-second-entry`, `prop:parameter-field`(iv), (vii),
  `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {ΩD : Set (Tor (ellT T.L T.mT))}
  {E : ParameterFamilies T hG m n κ ΩD} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)} {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- The norm `‖A‖_{∞,*}` of a form on `Z(σ)` reads the configuration on the bonds of `Y(σ)`. -/
theorem landauFieldNorm_congr_of_ySigma {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {Ω : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR Ω} (h₃ : 3 ≤ T.mM)
    {U U' : Config N (SequenceAverages.N0 T)}
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      U μ x = U' μ x) (w : Bp T → ℝ) (A : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) :
    landauFieldNorm U w A.val = landauFieldNorm U' w A.val := by
  have key (i ν : Fin 4) :
      Dfw (PairConcrete.aC T) U i (A.val ν) = Dfw (PairConcrete.aC T) U' i (A.val ν) := by
    funext x
    by_cases hx : A.val ν (x + unit _ i) = 0
    · simp [Dfw, hx, Ad]
    obtain ⟨q, -, hq, y, hy, hyx⟩ := space_ne_zero_mem A hx
    have h4 : x + unit _ i ∈ enl q 4 := by
      change dist (T.ef (x + unit _ i)) _ ≤ _
      rw [← hyx]
      exact hy
    have h5 := (enl_step h₃ h4 i).2
    rw [add_sub_cancel_right] at h5
    simp only [Dfw, hU i x (hq (enl_mono q (by norm_num) h5)) (hq (enl_mono q (by norm_num) h4))]
  simp only [landauFieldNorm, key]

/-- **The bound of the data and of the source reads the quadruple on `Y(σ)` only.** -/
theorem IsSmallSource.congr_eqOn {a : ℝ} (h𝔟 : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟) (h₃ : 3 ≤ T.mM)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s Φ')
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) : E.IsSmallSource Yc σ s Φ' a 𝔧 𝔟 where
  mem := h𝔟.mem
  le := by
    rw [← force_congr h h' hΦ (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl,
      ← landauFieldNorm_congr_of_ySigma h₃ fun μ x hx hx' ↦ (hΦ.2.1 μ x hx hx').1]
    exact h𝔟.le

/-- **The operators with parameters read the second entry of the quadruple, and not its forms**
(Core `lem:second-entry`(i)), at two quadruples with one configuration in `Gᶜ`. -/
theorem IsPairFunction.operators_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s Φ') (hU : Φ'.U = Φ.U) (hG' : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x → Φ'.J μ x = Φ.J μ x) :
    E.operators Yc σ s Φ' = E.operators Yc σ s Φ := by
  have hOk : VOk G Φ := ⟨hG', fun _ _ _ ↦ h.skew _ _ _⟩
  have hOk' : VOk G Φ' := ⟨hU ▸ hG', fun _ _ _ ↦ h'.skew _ _ _⟩
  have hgood {I : Type} (ω : I → RWalk E.hD E.RW) (i : I)
      (hi : walkParam m n Yc (extendParam σ fun c ↦ s c) (ω i) ≠ 0) :=
    have hX := walkParam_sub_YSigma E.le_top (ω i) hi
    (⟨h.adm.mono hX, h'.adm.mono hX, fun μ x hx ↦ hJ μ x (six_interior hX hx)⟩ :
      WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
        (ω i).X Φ ∧ WalkFamilies.Admissible E.hD E.RW
          (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (ω i).X Φ' ∧
            GridMaps.JAgree (ω i).X Φ Φ')
  have h₁ := opParam_congr_proper hE.H m n Yc _ hOk hOk' hU (hgood E.ωH)
  have h₂ := opParam_congr_proper hE.H₀ m n Yc _ hOk hOk' hU (hgood E.ω₀)
  have h₃ := opParam_congr_proper hE.Gt m n Yc _ hOk hOk' hU (hgood E.ωT)
  unfold operators paramTripleOps
  rw [h₁, h₂, h₃]

/-- The function `𝓗_𝔧(s; 𝔟)` is the solution at the triple of the operators with parameters (Core
`def:parameter-operators`(ii)). -/
theorem sourceSolution_eq_tripleSolCan : E.sourceSolution Yc σ s Φ 𝔧 𝔟 =
    tripleSolCan hG (ZSigma E.hD m n Yc σ) Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃ E.a₅
      (rowsOf _ 𝔟) ((E.operators Yc σ s Φ).green (retainedTripleCompress hG _ 𝔧)) :=
  rfl

/-- **The function `𝓗_𝔧(s; 𝔟)` reads the second entry of the quadruple, and not its forms** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv), (vii)). -/
theorem IsPairFunction.sourceSolution_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 𝔧' 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val = (E.sourceSolution Yc σ s' Φ' 𝔧' 𝔟').val := by
  obtain ⟨V, hVG, h₁, h₁', hJ⟩ := hΦ.exists_config hU
  have hd := h.congr_config h₁
  have hd' := h'.congr_config h₁'
  have hds : E.IsDefinedAt Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ :=
    ⟨hd.cells, hd.norm_lt, hd'.lie, hd'.skew, hd'.adm⟩
  have hop := hE.operators_eq hd hds rfl hVG hJ
  have hJ' : AgreeOnBonds (ZSigma E.hD m n Yc σ) (retainedTripleSource V (Φ.K, Φ.ψ, Φ.p))
      (retainedTripleSource V (Φ'.K, Φ'.ψ, Φ'.p)) := fun μ x hx ↦
    hJ μ x (Z_bond_interior hE.three_le (Set.Subset.refl (YSigma (S := T) m n Yc σ)) hx)
  -- the function at the two quadruples with the configuration `V`
  have key : E.sourceSolution Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ 𝔧 𝔟 =
      E.sourceSolution Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ 𝔧 𝔟 := by
    rw [sourceSolution_eq_tripleSolCan, sourceSolution_eq_tripleSolCan, hop]
    exact tripleSolCan_congr_source_on hG _ V hJ' _ _ _ _ _
  have hsm := h𝔟.congr_eqOn hE.three_le h hd h₁
  have hsm' : E.IsSmallSource Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ 1 𝔧 𝔟 := by
    refine ⟨hsm.mem, ?_⟩
    have := hsm.le
    rwa [force, ← hop] at this
  rw [sourceSolution_congr h hd h₁ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h𝔟 hsm fun _ _ ↦ rfl, ← key]
  exact sourceSolution_congr hds h' h₁'.symm hs hj hsm' h𝔟' hbb

/-- **The function `𝓗_𝔧` in a frame reads the second entry of the pair, and not its divergence form
or its frame** (Core `def:chain-fields`, with `lem:second-entry`(i) and `prop:parameter-field`(iv),
(vii)): it is the same in two frames of one pair on `Y(σ)` whose transition has values in `G`
there. -/
theorem IsPairFunction.framedSourceSolution_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k'))
    (hk : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 = E.framedSourceSolution Yc σ s' Φ' k' 𝔧' 𝔟' := by
  obtain ⟨u, huG, huY, -, hΨ'⟩ := hΦ.exists_gauge hk
  have hΨ := h.gauge_of_mem huG
  have hle := G.carrier_le_complexified
  have hu' (x) (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (u x) X‖ ≤ 16 * ‖X‖ := by
    linarith [RetainedUnit.norm_Ad_G_le (huG x) X, norm_nonneg X]
  have hAd {x} (hx : x ∈ YSigma (S := T) m n Yc σ) (X : Matrix (Fin N) (Fin N) ℂ) :
      Ad (u x) (Ad (k x)⁻¹ X) = Ad (k' x)⁻¹ X := by
    rw [huY x hx, ← Ad_mul, mul_inv_cancel_right]
  have hin {c : LBond T} (hc : c.val.2.1 ∈ region T m n Yc σ) :
      BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ := by
    change T.ef _ ∈ region T m n Yc σ
    rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
  have key := hE.sourceSolution_eq (𝔧 := AdF1 u (AdF1 k⁻¹ 𝔧)) (𝔧' := AdF1 k'⁻¹ 𝔧') hΨ h' hΨ'
    (fun μ x hx hx' ↦ hΨ'.config μ x hx hx' ▸ hU μ x hx hx') hs
    (fun μ x hx ↦ (hAd hx _).trans (congrArg _ (hj μ x hx)))
    (h𝔟.gauge h hΨ (fun x ↦ hle (huG x)) hu') h𝔟' fun c hc ↦
      (hAd (hin hc) _).trans (congrArg _ (hbb c hc))
  rw [sourceSolution_gauge h hΨ (fun x ↦ hle (huG x)) hu' h𝔟] at key
  rw [framedSourceSolution, framedSourceSolution, ← key]
  funext μ x
  change Ad (k x) _ = Ad (k' x) (Ad (u x) _)
  by_cases hx : x ∈ YSigma (S := T) m n Yc σ
  · rw [huY x hx, ← Ad_mul, mul_inv_cancel_left]
  · rw [sourceSolution_apply_eq_zero hx]
    simp only [Ad, mul_zero, zero_mul]

end CoreLean.WilsonLoop.ParameterFamilies
