module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.LocalPartReal
public import CoreLean.WilsonLoop.Core.OperationTestsSmall
public import CoreLean.WilsonLoop.Core.WilsonTermsNumbers
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The local part of the Wilson part at small couplings — `prop:lumped-real`

The bound of `W^loc_X` in `Core/LocalPartReal.lean` has the errors `η_W(ε)`, `3ω'` and `ω₅`.  Here
they are at most a given `η > 0`, for all admissible systems of parameters with small couplings, and
the numbers of the bound are supplied, in the order of the Core: the numbers `K` of `thm:minimiser`,
the block size `M_c`, then `a_⋆` small, and `γ` small last.

The errors `ω'` and `ω₅` are each at most the fourth of the four numbers whose sum is `η_W`, with
other constants, since `R_n ≤ R_{h+1}` and the depth `N` is at least one.  So their limits are cases
of that of `η_W` (`AdmissibleConstants.exists_wilsonTermsBound_le`).

## Main statements

* `CoreLean.WilsonLoop.Label.oldRegionActionBound_le_wilsonTermsBound`,
  `CoreLean.WilsonLoop.outerActionBound_le_wilsonTermsBound`: `ω'` and `ω₅` against `η_W`.
* `CoreLean.WilsonLoop.eventually_exists_re_localWilsonPartInner_le`: the bound
  `W^loc_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η + 3(N + 1)β 𝒩_𝖻 t²` for admissible systems.

## Implementation notes

* The term `3(N + 1)β 𝒩_𝖻 t²` stays as it is: it is not small with `γ` alone, but one of the numbers
  of `η_L` in the Core as well.
* The plaquettes of `V` are at most `B ε_n` for any `B > 0`, chosen before `γ`.
* `0 ≤ q₁` is a condition of the limit of `η_W`.

## References

* Core, `prop:lumped-real` (the proof, "The local part"), `prop:wilson-terms`, "The numbers",
  `lem:old-region-configuration`, `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Numbers

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ}

/-- The fourth of the four numbers of `prop:wilson-terms`, alone. -/
theorem mul_exp_le_wilsonTermsBound {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε) (c g : ℝ) :
    C₀ * P.depth * (g ^ 2)⁻¹ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.aStar *
      Real.exp (-(c * (C.M * C.R n))) ≤ wilsonTermsBound C P n C₀ c g ε := by
  have hδ := (P.δ'_pos n).le
  have ha := P.aStar_pos.le
  have h₁ : 0 ≤ C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * P.δ' n ^ 3 /
      (g ^ 2 * P.aStar) := by positivity
  have h₂ : 0 ≤ C₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 7 * ε) *
      (P.δ' n + (C.M : ℝ) ^ 7 * ε) / (g ^ 2 * (C.L : ℝ) ^ (2 * P.depth)) := by positivity
  have h₃ : 0 ≤ C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 6 * ε) *
      P.δ' n ^ 2 / g ^ 2 := by positivity
  have h : C₀ * P.depth * (g ^ 2)⁻¹ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.aStar *
      Real.exp (-(c * (C.M * C.R n))) = C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
        P.aStar / (g ^ 2 * Real.exp (c * (C.M * C.R n))) := by
    rw [Real.exp_neg]
    field_simp
  rw [h, wilsonTermsBound]
  linarith

/-- **`ω'` is at most a number of the kind of `η_W`** (Core, `lem:old-region-configuration`,
`prop:wilson-terms`), since `R_n ≤ R_{h+1}`. -/
theorem Label.oldRegionActionBound_le_wilsonTermsBound (hn : P.oldOrder n < n) (hnk : n ≤ C.k)
    {Co Cω δ ε : ℝ} (hCo : 0 ≤ Co) (hCω : 0 ≤ Cω) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (g : ℝ) :
    oldRegionActionBound C P n Co Cω δ g ≤
      wilsonTermsBound C P n (Co * Cω * C.L ^ 4 * P.aStar) δ g ε := by
  have ha := P.aStar_pos.le
  have hR : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by exact_mod_cast C.R_anti hn hnk
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hle : (C.M : ℝ) * C.R n ≤ C.L * C.M * C.R (P.oldOrder n + 1) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hL)
  refine le_trans ?_ (mul_exp_le_wilsonTermsBound (by positivity) hε δ g)
  rw [oldRegionActionBound, oldRegionFieldBound]
  calc _ = Co * Cω * C.L ^ 4 * P.aStar * P.depth * (g ^ 2)⁻¹ *
        (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.aStar *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by ring
    _ ≤ _ := by gcongr

/-- **`ω₅` is at most a number of the kind of `η_W`** (Core, `prop:lumped-real`, "The local part",
(5), `prop:wilson-terms`), since `R_n ≤ R_{h+1}` and `N ≥ 1`. -/
theorem outerActionBound_le_wilsonTermsBound (hn : P.oldOrder n < n) (hnk : n ≤ C.k) {A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (δ g : ℝ) :
    A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * P.aStar ^ 2 * Real.exp (-(δ * C.M * C.R n / 8)) ≤
      wilsonTermsBound C P n (A * C.L ^ 4 * P.aStar) (δ / 8) g ε := by
  have ha := P.aStar_pos.le
  have hR : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by exact_mod_cast C.R_anti hn hnk
  have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  refine le_trans ?_ (mul_exp_le_wilsonTermsBound (by positivity) hε (δ / 8) g)
  calc _ = A * C.L ^ 4 * P.aStar * 1 * (g ^ 2)⁻¹ * (C.M * C.R n) ^ 4 * P.aStar *
          Real.exp (-(δ / 8 * (C.M * C.R n))) := by ring_nf
    _ ≤ _ := by gcongr

end Numbers

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ}

/-- **The local part at a real pair, for small couplings** (Core, `prop:lumped-real`, the proof,
"The local part"), with all the numbers supplied.  For the numbers `K` of `thm:minimiser` beyond
some thresholds, a number `Kd` and every block size `M_c = L^{eMc}` beyond a bound there are `c₉`,
`B₈` of `prop:free-data` and `a₀ > 0`; for `a_⋆ ≤ a₀`, the constants `a` of `def:admissible`, `M`,
`B` and `η > 0` there is `γ₀ > 0` such that the following holds in every admissible system with a
last coupling of at most `γ₀`.  Let the operation have the depth and the thresholds of the system,
let `X` be small and old, let the plaquettes of `V` in `X` be at most `B ε_n`, and let the real
fields `F`, `B'`, `B_j` have the bounds of `lem:label-data-real`.  Then, with `c^{(0)}_X` and
`U^r_0` formed at `V` and these fields,

`W^loc_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η + 3(N + 1)β 𝒩_𝖻 t²`,  `t = 2L²B₃a_⋆`,

for any bound `β` of `|g_{i-1}⁻² - g_i⁻²|`, `h ≤ i ≤ n`. -/
theorem eventually_exists_re_localWilsonPartInner_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in atTop, ∃ c₉ B₈ : ℝ,
        K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ a : AdmissibleConstants, 0 ≤ a.q₁ → ∀ (M : ℕ) (B₀ η : ℝ), 0 < B₀ → 0 < η →
      ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M →
        ĝ S.k ≤ γ₀ →
      ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 𝔫.g = S.coupling →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
        (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
        ℓ.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
        (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (S.cellNum n)) (F : Data G S.toScales)
        (B' : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 (B₀ * S.ε n) V F B' B →
      ∃ W : Data G S.toScales,
        W.toComplex =
          hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ (B₀ * S.ε n) R V V.toConfig B' F.toComplex ∧
        ∀ (β : ℝ) (φ : ℕ → Site S.size → ℝ), ℓ.AreCutoffs φ →
          (∀ i, P.oldOrder n ≤ i → i ≤ n →
            |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
          (ℓ.localWilsonPartInner X S.coupling φ
              ((hX.realLabelConfig hL 𝔫 W B 0).extend F.background).toConfig
              ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re ≤
            -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site S.size)).indicator
                (invCouplingSq S.coupling φ n))
                ((ℓ.boxHalfMinimiser P X 𝔫 F).extend F.background).toConfig).re + η +
              3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
                (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
                (2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 := by
  obtain ⟨Q', hQ'⟩ := exists_comparesAt_minimiserConstants L hr hG
  filter_upwards [MinimiserConstants.eventually_exists_wilsonTermsNumbers hr hG hL28]
    with K ⟨hK, Kd, hS, Hnum⟩
  obtain ⟨Co, Cω, eMc₀, hCo, hCω, H⟩ := hS.exists_re_localWilsonPartInner_le hL28 hK (hQ' K)
  refine ⟨Kd, hS, ?_⟩
  filter_upwards [Hnum, eventually_ge_atTop eMc₀]
    with eMc ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, hsum⟩ heMc₀
  obtain ⟨a₀, δ, C₀, c, A, ha₀, hδ, hC₀, hc₀, hA, H⟩ := H heMc₀ hMc hc hb hQ hsum
  refine ⟨c₉, B₈, hc, a₀, ha₀, fun aStar ha haa a hq M B₀ η hB₀ hη ↦ ?_⟩
  obtain ⟨c₁₀', cX, hc₁₀', -, hcX, H⟩ := H aStar ha haa
  have hL₁ : 1 < L := by omega
  have hη' : 0 < η / 5 := by positivity
  have hδ₁ := Q'.δ₂_pos
  have hδ₂ := Q.δ₂_pos
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_labelDataSize_le hL₁ M hδ hcX aStar B₀
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_box_smallness L M (by positivity : 0 < 5 * c₁₀' / B₀)
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_wilsonTermsBound_le hq hL₁ M hC₀ hc₀ hB₀.le hη' aStar
  obtain ⟨γ₄, hγ₄, G₄⟩ := a.exists_wilsonTermsBound_le hq hL₁ M
    (by positivity : 0 ≤ Co * Cω * (L : ℝ) ^ 4 * aStar) (half_pos hδ₁) hB₀.le hη' aStar
  obtain ⟨γ₅, hγ₅, G₅⟩ := a.exists_wilsonTermsBound_le hq hL₁ M
    (by positivity : 0 ≤ A * (L : ℝ) ^ 4 * aStar) (by positivity : 0 < Q.δ₂ / 8) hB₀.le hη' aStar
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), by positivity, ?_⟩
  intro S ĝ hSa hSM hg hL 𝔫 h𝔫 h𝔱 h𝔤 n ℓ P X hX hℓ hPa hd hδ' R V F B' B hF
  simp only [le_min_iff] at hg
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅⟩ := hg
  obtain rfl := h𝔫.L_eq
  subst hPa hSM
  have hn := ℓ.ord_le
  have hold := hX.oldOrder_lt
  have hε : 0 < B₀ * S.ε n := mul_pos hB₀ (S.ε_pos n hn)
  have hsm := G₂ hSa rfl rfl hg₂ n hn
  have h16 := hsm.pow_sixteen_mul_ε_le
  have h5 := hsm.pow_five_mul_R_mul_ε_le
  rw [le_div_iff₀ hB₀] at h16 h5
  obtain ⟨W, hW, H⟩ := H S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl (B₀ * S.ε n) hε
    (by linarith) (by linarith) (G₁ hSa rfl rfl hg₁ P rfl n hn hold hd hδ').2 R V F B' B hF
  refine ⟨W, hW, fun β φ hφ hβ ↦ ?_⟩
  have key := H (S.stepNumbers ĝ) a.thresholdData β φ hℓ hφ hSa.stepNumbers h𝔤 hβ
  rw [h𝔤] at key
  have e₃ := G₃ hSa rfl rfl hg₃ P rfl n hn hold hd (hδ' n le_rfl)
  have e₄ := (oldRegionActionBound_le_wilsonTermsBound hold hn hCo hCω (half_pos hδ₁).le hε.le
    (S.coupling n)).trans (G₄ hSa rfl rfl hg₄ P rfl n hn hold hd (hδ' n le_rfl))
  have e₅ := (outerActionBound_le_wilsonTermsBound hold hn hA hε.le Q.δ₂ (S.coupling n)).trans
    (G₅ hSa rfl rfl hg₅ P rfl n hn hold hd (hδ' n le_rfl))
  linarith

end CoreLean.WilsonLoop
