import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
import CoreLean.WilsonLoop.Core.CellCentreDistance
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
import CoreLean.WilsonLoop.Core.RegularFieldsMove
import CoreLean.WilsonLoop.Core.StepFunctional
import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The minimal configuration of moved data — `thm:background-field`(ii), (iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`) moves the minimal
configuration `U₀` of regular data `V₀` to that of the moved data `V_B = e^{iB}V₀`: for real `B`
with `‖B‖_∞ ≤ C_d ε₁`, the minimiser of `V_B` in the axial gauge of `U₀` is
`U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` (`eq:moved-minimiser`), with `w_B` a gauge transformation with
values in `G` and a form `𝓗(𝔟_B)` with values in `𝔤` bounded by
`‖𝓗‖_{∞,*} + ‖D^*D𝓗‖_{∞,(-3)} ≤ B₆‖B‖_∞` (`eq:background-bounds`).

This file states the theorem for our sequences, at the numbers `K` of `thm:minimiser`, with the
norm of `eq:background-bounds` read on upstream's sequence
(`RetainedVariational.backgroundFieldNorm`), and derives its form for the minimal configurations
`U_p(W)` of the torus (`torusBackground`), on which the fluctuation integrals of the steps are
read: on the torus sequence of the order `p` every site lies in the layer `p`, of the spacing
`a_p`, so that the norm bounds the size of `𝓗` in the units of `a_p` (`MoveBound`), and any two
minimal configurations of the same data lie in one orbit of the gauge transformations
(`thm:minimiser`(ii)).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_backgroundField_isMinimal`: for every
  sequence which fits `K` with `M ≥ M_c` and `R ≥ 27`, a minimal configuration `U` of regular data
  moves to the minimal configuration `(e^{ia₀𝓗}U)^w` of the moved data, with `𝓗` of the norm
  `B₆‖B‖_∞`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_torusBackground_move_eq_gauge`:
  `U_p(e^{iB}W) = (e^{ia₀𝓗}U_p(W))^w` with `𝓗` of the size `B₆‖B‖_∞` in the units of `a_p`.
* `CoreLean.WilsonLoop.isMinimal_torusBackground`: `U_p(W)` is minimal for the data `W`.
* `CoreLean.WilsonLoop.MoveBound.of_backgroundFieldNorm_le_torus`: on the torus sequence of the
  order `p` the norm of `eq:background-bounds` bounds the size in the units of `a_p`.
* `CoreLean.WilsonLoop.Data.expMul_single_ofLayer`: the data `e^{iB}W` on one layer.

## Implementation notes

* **The route.**  The general statement is proved on upstream's sequences
  (`CoreLean.RetainedVariational.exists_backgroundField`, `Core/BackgroundField.lean`); the bridge
  is described in its docstring.  The hypotheses `M ≥ M_c` and `R ≥ 27` are those of upstream's
  theorem and of `cor:minimiser-regular`.
* **The constants.**  As in the Core, `M_c` and `B₆` depend on `L` and `G` only; the threshold
  depends on the numbers `K`.

## References

* Core `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `eq:background-bounds`,
  `thm:minimiser`(i), (ii), `def:norms`, `cor:minimiser-regular`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The moved data on one layer -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data `e^{iB}W` on one layer** (Core, `thm:background-field`: `V_B = e^{iB}V₀`): the data
`W` on the layer `p` moved by the rows `B` carried by that layer are the data `e^{iB}W` on that
layer. -/
theorem Data.expMul_single_ofLayer {S : Scales} (hG : G.LieInput) (p : ℕ)
    (W : GField G (S.cellNum p)) (B : Form1 N (S.cellNum p)) (hB : ∀ μ x, B μ x ∈ G.lie) :
    Data.expMul hG (Pi.single p fun b ↦ LieSpace.mk (B b.1 b.2) (hB b.1 b.2)) (Data.ofLayer p W) =
      Data.ofLayer p (W.move B hB) := by
  funext j μ x
  rcases eq_or_ne j p with rfl | hj
  · simp only [Data.expMul_apply, Pi.single_eq_same, Data.ofLayer_same]
    rfl
  · simp [Data.expMul_apply, Pi.single_eq_of_ne hj, Data.ofLayer, Pi.mulSingle_eq_of_ne hj]

/-! ### The weighted bounds of a background field on the torus -/

section Norm

variable {n n' : ℕ}

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **A site of `Ω_p` lies in a block of the spacing at least `a_p`**: the scale of the block of a
site of `Ω_p` (of upstream's sequence `D.toSeqDom`) is at least `p`. -/
theorem DomainSeq.spacing_le_vectorBlockSpacing (D : DomainSeq S e he R) {p : ℕ} (hp : p ≤ S.k)
    {x : Site (SequenceAverages.N0 D.toSeqDom)} (hx : x.cast D.size_eq_N0.symm ∈ D.Ω p) :
    S.spacing p ≤ WalkLocal.vectorBlockSpacing D.toSeqDom x := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  rw [S.spacing_eq_pow_mul, WalkLocal.vectorBlockSpacing, D.a0_toSeqDom, DomainSeq.toSeqDom_L,
    mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL ?_) (S.spacing_pos 0).le
  unfold Blocks.DomSeq.sc
  classical
  exact Nat.le_findGreatest (by simpa using hp) ((D.mem_toSeqDom_toDomSeq_Ω).2 hx)

/-- On the torus sequence of the order `p` every block has the spacing at least `a_p`: every site
lies in `Ω_p`. -/
theorem DomainSeq.spacing_le_vectorBlockSpacing_torus {p : ℕ} (hp : p ≤ S.k)
    (x : Site (SequenceAverages.N0 (DomainSeq.torus S e he R p hp).toSeqDom)) :
    S.spacing p ≤ WalkLocal.vectorBlockSpacing (DomainSeq.torus S e he R p hp).toSeqDom x :=
  DomainSeq.spacing_le_vectorBlockSpacing _ hp
    (by rw [DomainSeq.torus_Ω_of_le le_rfl]; exact Finset.mem_univ _)

/-- **The weighted bounds of a background field on the torus** (Core, `eq:background-bounds`,
`def:norms`): on the torus sequence of the order `p`, a form `H` whose norm of
`eq:background-bounds` at `U` (`RetainedVariational.backgroundFieldNorm`) is at most `ρ` has the
size `ρ` at `U` in the units of `a_p` (`MoveBound`): `a_p|H| ≤ ρ`, `a_p²|∇_U H| ≤ ρ` and
`a_p³|D_U^*D_U H| ≤ ρ`, every block having the spacing at least `a_p`. -/
theorem MoveBound.of_backgroundFieldNorm_le_torus {p : ℕ} (hp : p ≤ S.k)
    {U : Config N S.size} {H : Form1 N S.size} {ρ : ℝ}
    (h : RetainedVariational.backgroundFieldNorm (S := (DomainSeq.torus S e he R p hp).toSeqDom)
      (U.cast (DomainSeq.torus S e he R p hp).size_eq_N0)
      (Form1.cast (DomainSeq.torus S e he R p hp).size_eq_N0 H) ≤ ρ) :
    MoveBound (S.spacing 0 : ℂ) U H (S.spacing p) ρ := by
  set D := DomainSeq.torus S e he R p hp
  have hd := D.size_eq_N0
  have ha : (PairConcrete.aC D.toSeqDom) = (S.spacing 0 : ℂ) := by
    rw [PairConcrete.aC, D.a0_toSeqDom]
  have hsp := fun x : Site S.size ↦ DomainSeq.spacing_le_vectorBlockSpacing_torus (e := e)
    (he := he) (R := R) hp (x.cast hd)
  have hap := S.spacing_pos p
  refine ⟨fun μ x ↦ ?_, fun μ ν x ↦ ?_, fun μ x ↦ ?_⟩
  · have h1 := WalkLocal.vectorBlockSpacing_mul_norm_le_landauFieldNorm (U.cast hd)
      (Form1.cast hd H) μ (x.cast hd)
    rw [Form1.cast_apply_cast] at h1
    exact (mul_le_mul_of_nonneg_right (hsp x) (norm_nonneg _)).trans (h1.trans
      ((RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _).trans h))
  · have h1 := WalkLocal.vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm (U.cast hd)
      (Form1.cast hd H) μ ν (x.cast hd)
    rw [ha, Dfw_cast] at h1
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hap.le (hsp x) 2) (norm_nonneg _)).trans
      (h1.trans ((RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _).trans h))
  · have h1 := WalkLocal.vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := D.toSeqDom) 3
      (Ds2 (PairConcrete.aC D.toSeqDom) (U.cast hd)
        (D1 (PairConcrete.aC D.toSeqDom) (U.cast hd) (Form1.cast hd H))) μ (x.cast hd)
    rw [ha, Ds2_D1_cast] at h1
    have h2 := RetainedVariational.landauValueNorm_Ds2_D1_le_backgroundFieldNorm (S := D.toSeqDom)
      (U.cast hd) (Form1.cast hd H)
    rw [ha] at h2
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hap.le (hsp x) 3) (norm_nonneg _)).trans
      (h1.trans ((by exact_mod_cast h2 : _ ≤ _).trans h))

end Norm

/-! ### The minimal configuration of the torus is minimal -/

section Minimal

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

omit [NeZero N] in
/-- **`U_p(W)` is minimal** (Core, `def:step-setting`(iii), `thm:minimiser`(i)): if
`thm:minimiser` holds on the torus sequence of the order `p` (`MinimalOrbit`) and the data `W` on
the layer `p` are regular with the constant `a^v_1 ≥ 0`, then `U_p(W)` (`torusBackground`) is
minimal in `𝔘(a^v_0) ∩ 𝔙(W)`.  At `p = 0` the constraint `M^0 U = W` leaves the field `W` alone. -/
theorem isMinimal_torusBackground (hRM : 2 * S.L ≤ R * S.L ^ e) {a₀v a₁v B₃ : ℝ} {p : ℕ}
    (hp : p ≤ S.k)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) a₁v) :
    IsMinimal hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v (Data.ofLayer p W)
      (SupportField.restrict Finset.univ (torusBackground hr hG S e he R a₀v a₁v p hp W)) := by
  have hmin := isMinimal_axialMinimiser (𝔱 := TransportRule.mean S hr hG) hRM
    (DomainSeq.torus S e he R p hp).containsLayerBlocks_univ
    (DomainSeq.torus S e he R p hp).containsΩOneBonds_univ H ha₁ hW
  rcases eq_or_ne p 0 with rfl | hp0
  · -- at the order `0` the minimiser is the field `W` itself
    convert hmin using 1
    set U := axialMinimiser hr (DomainSeq.torus S e he R 0 hp) Finset.univ hG
      (TransportRule.mean S hr hG) a₀v a₁v (Data.ofLayer 0 W)
    have hdata := (DomainSeq.torus_mem_fieldsWithData_univ_iff hr).1 hmin.1.2
    rw [Data.ofLayer_same] at hdata
    rw [torusBackground_zero, ← SupportField.restrict_extend (Data.ofLayer 0 W).background U]
    congr 1
    funext μ x
    rw [GField.cast_apply_eq]
    symm
    calc U.extend (Data.ofLayer 0 W).background μ x =
        fieldAverage S hr 0 hp (U.extend (Data.ofLayer 0 W).background) μ
          (x.cast S.cellNum_zero.symm) := by
          rw [S.fieldAverage_zero_apply hr hp S.cellNum_zero, Site.cast_cast_symm]
      _ = W μ (x.cast S.cellNum_zero.symm) := by rw [hdata]
  · rw [torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hp hp0, stepBackgroundField,
      SupportField.restrict_extend]
    exact hmin

end Minimal

namespace MinimiserConstants

variable (hG L) in
/-- **The minimal configuration of moved data** (Core, `thm:background-field`(ii), (iii),
`eq:moved-minimiser`, `eq:background-bounds`): for a connected group there are numbers `M_c`,
`B₆ > 0`, `C_d ≥ 1` and `C'_d ≥ 1`, depending on `L` and `G` only, such that at numbers `K` at
which `thm:minimiser` holds (`IsMinimalOrbit`) there is a threshold `c > 0` with the following
property.  For every sequence `D` which fits `K`, with the block size `M ≥ M_c` and the separation
`R ≥ 27`, every datum `V` regular on the torus with a constant `ε ≤ c`, every minimal
configuration `U` of `V` on the torus (in `𝔘(a^v_0) ∩ 𝔙(V)`), and every function `B` on the
bonds of the lattices `T^{(j)}` with values in `𝔤` and `‖B‖_∞ ≤ ρ ≤ c`:
* the moved data `V_B = e^{iB}V` are regular with the constant `C'_d ε₁`, `ε₁ = max {ε, ρ/C_d}`;
* there are a form `𝓗` with values in `𝔤` with the norm of `eq:background-bounds` at `U`
  (`RetainedVariational.backgroundFieldNorm`, on upstream's sequence `D.toSeqDom`) at most `B₆ρ`,
  and a gauge transformation `w`, such that `(e^{ia₀𝓗}U)^w` is a minimal configuration of `V_B`.

The proof is upstream's `CoreLean.RetainedVariational.exists_backgroundField` on `D.toSeqDom`,
whose numbers `M_c`, `B₆`, `C_d`, `C'_d` are those here, at `ε₁ = max {ε, ρ/C_d}`; the threshold
`c` makes `ε₁` and `C'_d ε₁` small against `a^v_1`, `a'_1`, `α_M`, `a^v_0`, `a'_0` and the numbers
`B₃`, `B'_3` (the Core reduces `a^v_1` in `thm:background-field`).  Our minimal configuration `U`
is a base of upstream's theorem with its numbers
(`MinimalOrbit.isBackgroundBase_of_isBackgroundBase`, `Core/BackgroundBaseBridge.lean`: the
minimal configurations of the classes `𝔘(a^v_0)` and `𝔘(a'_0)` agree, each containing the
minimiser of the other); our moved data on the bonds of the layers are upstream's
(`Data.toLayer_expMul`); the moved minimiser `(e^{ia₀𝓗}U)^w` is upstream's
(`GField.cast_toConfig_gauge_move`), with `𝓗` real (`LandauCriticalField.mem_lie`); and it is
minimal in our class (`MinimalOrbit.isMinimal_of_minimalField`).

The statement is on the torus, as `thm:background-field` (on a support `W` the regularity of the
data on `W` does not give it on the torus; `lem:support` moves the minimal configurations between
the two, `isMinimal_restrict_univ_iff_restrict`). -/
theorem exists_backgroundField_isMinimal [ConnectedSpace G.carrier] :
    ∃ Mc : ℕ, ∃ B₆ > (0 : ℝ), ∃ Cd ≥ (1 : ℝ), ∃ Cd' ≥ (1 : ℝ), ∀ {r : ℝ} (hr : G.IsLogRadius r)
      {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ}
      {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), K.Fits D → Mc ≤ S.L ^ e →
      27 ≤ R →
      ∀ {V : Data G S} {ε : ℝ}, ε ≤ c → IsRegularData hr D Finset.univ V ε →
      ∀ {U : GField G S.size},
        IsMinimal hr D Finset.univ hG K.a₀v V (SupportField.restrict Finset.univ U) →
      ∀ (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) {ρ : ℝ},
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ ρ) → ρ ≤ c →
        IsRegularData hr D Finset.univ (Data.expMul hG B V) (Cd' * max ε (ρ / Cd)) ∧
        ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie),
          RetainedVariational.backgroundFieldNorm (S := D.toSeqDom)
            (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) ≤ B₆ * ρ ∧
          ∃ w : Site S.size → G.carrier,
            IsMinimal hr D Finset.univ hG K.a₀v (Data.expMul hG B V)
              (SupportField.restrict Finset.univ
                ((U.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge w)) := by
  obtain ⟨Mc, aV0, aV1, B₃', Cd, Cd', _Ccf, B₆, _B₆', _δ₂, _a₅, haV0, haV1, hB₃', hCd, hCd', -, hB₆,
    -, -, -, -, hbg⟩ := RetainedVariational.exists_backgroundField hG G.isClosed_mats
      G.isConnected_carrier L (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num) one_pos
  have hCd'1 : 1 ≤ Cd' := by linarith
  refine ⟨Mc, B₆ + 1, by linarith, Cd, hCd, Cd', hCd'1, fun {r} hr {K} h ↦ ?_⟩
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have h10 := K.ten_le_pow_eM₁
      rw [zero_pow (by have := K.two_le_eM₁; omega)] at h10
      omega
    · exact hL
  -- the threshold: every number below is at most `κ ε₁ ≤ m`
  set m := min (min aV1 K.a₁v) (min (avgDomainConst N r L) (min aV0 K.a₀v))
  have hm : 0 < m := lt_min (lt_min haV1 K.a₁v_pos)
    (lt_min (avgDomainConst_pos hr.pos hL) (lt_min haV0 K.a₀v_pos))
  set κ := Cd' * K.B₃ * B₃'
  have hκ1 : 1 ≤ κ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCd'1 K.one_le_B₃) hB₃'
  refine ⟨m / κ, div_pos hm (by linarith),
    fun {S e he R} _ D hfit hMc hR {V ε} hε hV {U} hU B {ρ} hB hρ ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hB 0 (0, 0))
  set ε₁ := max ε (ρ / Cd)
  have hε₁0 : 0 ≤ ε₁ := (div_nonneg hρ0 (by linarith)).trans (le_max_right _ _)
  have hκε : κ * ε₁ ≤ m := by
    rw [← le_div_iff₀' (by linarith)]
    exact max_le hε ((div_le_self hρ0 hCd).trans hρ)
  have hsmall : ∀ x, x ≤ κ → x * ε₁ ≤ m := fun x hx ↦
    (mul_le_mul_of_nonneg_right hx hε₁0).trans hκε
  have hB₃1 := K.one_le_B₃
  have hκ : κ = Cd' * K.B₃ * B₃' := rfl
  have h1 : ε₁ ≤ m := by simpa using hsmall 1 hκ1
  have hle : ∀ {x y z : ℝ}, x ≤ Cd' → y ≤ K.B₃ → z ≤ B₃' → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x * y * z ≤ κ := fun hx hy hz h0x h0y h0z ↦ by
    rw [hκ]
    exact mul_le_mul (mul_le_mul hx hy h0y (by linarith)) hz h0z (by positivity)
  have h2 : Cd' * ε₁ ≤ m := hsmall _ (by
    simpa using hle le_rfl hB₃1 hB₃' (by linarith) zero_le_one zero_le_one)
  have h3 : K.B₃ * ε₁ ≤ m := hsmall _ (by
    simpa using hle hCd'1 le_rfl hB₃' zero_le_one (by linarith) zero_le_one)
  have h4 : K.B₃ * (Cd' * ε₁) ≤ m := by
    rw [← mul_assoc, mul_comm K.B₃]
    exact hsmall _ (by simpa using hle le_rfl le_rfl hB₃' (by linarith) (by linarith) zero_le_one)
  have h5 : B₃' * ε₁ ≤ m := hsmall _ (by
    simpa using hle hCd'1 hB₃1 le_rfl zero_le_one zero_le_one (by linarith))
  have h6 : B₃' * (Cd' * ε₁) ≤ m := by
    rw [← mul_assoc, mul_comm B₃']
    exact hsmall _ (by simpa using hle le_rfl hB₃1 le_rfl (by linarith) zero_le_one (by linarith))
  have hmaV1 : m ≤ aV1 := (min_le_left _ _).trans (min_le_left _ _)
  have hma₁ : m ≤ K.a₁v := (min_le_left _ _).trans (min_le_right _ _)
  have hmM : m ≤ avgDomainConst N r L := (min_le_right _ _).trans (min_le_left _ _)
  have hmaV0 : m ≤ aV0 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hma₀ : m ≤ K.a₀v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the sequence
  have hSL : S.L = L := hfit.L_eq
  have hRM := Fits.two_mul_L_le hfit
  have hMO := h.minimalOrbit_univ hfit
  have hc₀ := Fits.a₀v_le_regAvgSmallConst hfit
  have hM : ∀ {x}, x ≤ m → x ≤ avgDomainConst N r S.L := fun hx ↦ hSL ▸ hx.trans hmM
  have hV₁ : IsRegularData hr D Finset.univ V ε₁ := hV.mono (le_max_left _ _)
  -- upstream's theorem on `D.toSeqDom`, at our minimal configuration
  obtain ⟨hex, hmain⟩ := hbg D.toSeqDom hSL hMc hR
  obtain ⟨U', hU'⟩ := hex (V.toLayer D) ε₁ (V.toLayer_mem D) hε₁0 (h1.trans hmaV1)
    ((isRegularData_univ_iff_of_le_avgDomainConst hr hRM (hM h1)).1 hV₁)
  have hbase := hMO.isBackgroundBase_of_isBackgroundBase hRM K.B₃_nonneg K.a₀v_pos.le hc₀ hε₁0
    (h1.trans hma₁) (hM h1) hV₁ hU hU' (h3.trans hmaV0) (h5.trans hma₀) (by linarith)
  obtain ⟨-, φ, w, hφ, -⟩ := hmain (h2.trans hmaV1) hbase
  -- the real rows of the move
  have hρε : ρ ≤ Cd * ε₁ := (div_le_iff₀' (by linarith)).1 (le_max_right _ _)
  have hBt : Data.toRows D B ∈ RetainedVariational.rowPolydisc G _ (Cd * ε₁) :=
    RetainedVariational.mem_rowPolydisc.2
      ⟨Data.toRows_mem_lie D B, (Data.norm_toRows_le D hρ0 hB).trans hρε⟩
  have hreg := hφ.regularData _ hBt
  rw [← Data.toLayer_expMul] at hreg
  have hreg' := (isRegularData_univ_iff_of_le_avgDomainConst hr hRM (hM h2)).2 hreg
  have hlie := (hφ.landauCriticalField _ hBt).mem_lie
  have hd := D.size_eq_N0
  set H : Form1 N S.size := Form1.cast hd.symm (φ (Data.toRows D B)) with hHdef
  have hH : ∀ μ x, H μ x ∈ G.lie := fun μ x ↦ by
    rw [hHdef, Form1.cast_apply_eq]
    exact hlie _ _
  have hHc : Form1.cast hd H = φ (Data.toRows D B) := by
    rw [hHdef, Form1.cast_cast, Form1.cast_rfl]
  refine ⟨hreg', H, hH, ?_, fun y ↦ ⟨w (Data.toRows D B) (y.cast hd),
    hφ.gauge_mem_carrier _ hBt _⟩, ?_⟩
  · rw [hHc]
    calc _ ≤ B₆ * ‖Data.toRows D B‖ :=
          hφ.norm_le _ (RetainedVariational.rowPolydisc_subset_rowPolydiscC hBt)
      _ ≤ B₆ * ρ := mul_le_mul_of_nonneg_left (Data.norm_toRows_le D hρ0 hB) hB₆
      _ ≤ (B₆ + 1) * ρ := by nlinarith
  · have hmin := hφ.minimalField _ hBt
    rw [← Data.toLayer_expMul] at hmin
    have e : (((U.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge
        fun y ↦ ⟨w (Data.toRows D B) (y.cast hd), hφ.gauge_mem_carrier _ hBt _⟩).toConfig.cast
          hd) = (AverageHolo.moveC (U.toConfig.cast hd)
            (PairConcrete.aC D.toSeqDom • φ (Data.toRows D B))).gauge
            (w (Data.toRows D B)) := by
      rw [GField.cast_toConfig_gauge_move, Form1.cast_smul, hHc, PairConcrete.aC,
        D.a0_toSeqDom]
      congr 1
      funext y
      simp only [Site.cast_cast_symm]
    refine hMO.isMinimal_of_minimalField hRM K.B₃_nonneg K.a₀v_pos.le hc₀ (by positivity)
      (h2.trans hma₁) hreg' (h4.trans hmaV0) (e ▸ hmin) (e ▸ ?_)
    exact RetainedVariational.retained_regularField_mono hG _ _ (h6.trans hma₀)
      (hφ.regularField _ hBt)

variable (hG L) in
/-- **The minimal configuration of moved data on the torus** (Core, `thm:background-field`(ii),
(iii), `eq:moved-minimiser`, `eq:background-bounds`, with `thm:minimiser`(ii)): for a connected
group there are numbers `M_c` and `B₆ > 0`, depending on `L` and `G` only, such that at numbers
`K` at which `thm:minimiser` holds there is a threshold `c > 0` with the following property.  For
every torus sequence of an order `p` which fits `K`, with `M ≥ M_c` and `R ≥ 27`, every field `W`
of `T^{(p)}` whose data are regular with a constant `ε ≤ c`, and every move `B` with values in `𝔤`
and `‖B‖_∞ ≤ c`, the minimal configuration `U_p(e^{iB}W)` of the moved data is a gauge transform
of `e^{ia₀𝓗}U_p(W)`, for a form `𝓗` with values in `𝔤` of the size `B₆‖B‖_∞` at `U_p(W)` in the
units of `a_p` (`MoveBound`: `a_p|𝓗| ≤ B₆‖B‖_∞`, `a_p²|∇𝓗| ≤ B₆‖B‖_∞` and
`a_p³|D^*D𝓗| ≤ B₆‖B‖_∞`).

From `exists_backgroundField_isMinimal` at the data `W` on the layer `p`
(`Data.expMul_single_ofLayer`): `U_p(W)` and `U_p(e^{iB}W)` are minimal
(`isMinimal_torusBackground`), the minimal configurations of the moved data form one orbit of the
gauge transformations (`thm:minimiser`(ii), `MinimalOrbit`), and on the torus sequence of the order
`p` the norm of `eq:background-bounds` bounds the size in the units of `a_p`
(`MoveBound.of_backgroundFieldNorm_le_torus`).  The hypotheses `M ≥ M_c` and `R ≥ 27` are those of
`cor:minimiser-regular` and of `CoreLean.RetainedVariational.exists_backgroundField`. -/
theorem exists_torusBackground_move_eq_gauge [ConnectedSpace G.carrier] :
    ∃ Mc : ℕ, ∃ B₆ > (0 : ℝ), ∀ {r : ℝ} (hr : G.IsLogRadius r) {K : MinimiserConstants G r L},
      K.IsMinimalOrbit hr hG → ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {p : ℕ} (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      Mc ≤ S.L ^ e → 27 ≤ R →
      ∀ {W : GField G (S.cellNum p)} {ε : ℝ}, ε ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) ε →
      ∀ (B : Form1 N (S.cellNum p)) (hB : ∀ μ x, B μ x ∈ G.lie), ‖B‖ ≤ c →
      ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie),
        MoveBound (S.spacing 0 : ℂ) (torusBackground hr hG S e he R K.a₀v K.a₁v p hp W).toConfig
          H (S.spacing p) (B₆ * ‖B‖) ∧
        ∃ w : Site S.size → G.carrier,
          torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W.move B hB) =
            ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W).move
              ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge w := by
  obtain ⟨Mc, B₆, hB₆, Cd, hCd, Cd', hCd', hgen⟩ := exists_backgroundField_isMinimal hG L
  refine ⟨Mc, B₆, hB₆, fun {r} hr {K} h ↦ ?_⟩
  obtain ⟨c, hc, hgen⟩ := hgen hr h
  have ha : K.a₁v / Cd' ≤ K.a₁v := div_le_self K.a₁v_pos.le hCd'
  refine ⟨min c (K.a₁v / Cd'), lt_min hc (div_pos K.a₁v_pos (by linarith)),
    fun {S e he R} _ {p} hp hfit hMc hR W ε hε hW B hB hBc ↦ ?_⟩
  have hRM := Fits.two_mul_L_le hfit
  have hMO := h.minimalOrbit_univ hfit
  have hU := isMinimal_torusBackground hRM hp hMO K.a₁v_pos.le
    (hW.mono ((hε.trans (min_le_right _ _)).trans ha))
  -- the move as rows on the layer `p`
  set B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG :=
    Pi.single p fun b ↦ LieSpace.mk (B b.1 b.2) (hB b.1 b.2)
  have hB' : ∀ j b, ‖LieSpace.val (B' j b)‖ ≤ ‖B‖ := fun j b ↦ by
    rcases eq_or_ne j p with rfl | hj
    · simp only [B', Pi.single_eq_same, LieSpace.val_mk]
      exact (norm_le_pi_norm (B b.1) b.2).trans (norm_le_pi_norm B b.1)
    · simp [B', Pi.single_eq_of_ne hj]
  obtain ⟨hreg, H, hH, hnorm, w, hmin⟩ := hgen _ hfit hMc hR (hε.trans (min_le_left _ _)) hW
    hU B' hB' (hBc.trans (min_le_left _ _))
  rw [Data.expMul_single_ofLayer] at hreg hmin
  -- the moved data are regular with `a^v_1`
  replace hreg := hreg.mono (show Cd' * max ε (‖B‖ / Cd) ≤ K.a₁v from by
    rw [← le_div_iff₀' (by linarith)]
    exact max_le ((hε.trans (min_le_right _ _)))
      ((div_le_self (norm_nonneg _) hCd).trans (hBc.trans (min_le_right _ _))))
  -- the two minimal configurations of the moved data lie in one orbit
  obtain ⟨g, hg⟩ := hMO.isMinimal_orbit _ K.a₁v K.a₁v_pos.le le_rfl hreg _ _ hmin
    (isMinimal_torusBackground hRM hp hMO K.a₁v_pos.le hreg)
  refine ⟨H, hH, MoveBound.of_backgroundFieldNorm_le_torus hp hnorm, ⇑(g : GaugeTransform _ _) * w,
    ?_⟩
  have e1 := SupportField.extend_restrict_univ
    (torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W.move B hB)) 1
  simp only at hg
  rw [← hg] at e1
  rw [← e1, ← GField.gauge_gauge, Subgroup.smul_def, ← SupportField.restrict_smul,
    SupportField.extend_restrict_univ, GField.smul_eq_gauge]
  rfl

end MinimiserConstants

end CoreLean.WilsonLoop
