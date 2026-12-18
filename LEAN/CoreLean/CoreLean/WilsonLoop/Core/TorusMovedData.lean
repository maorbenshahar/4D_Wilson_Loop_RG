import CoreLean.WilsonLoop.Core.TorusMovedBackground
import CoreLean.WilsonLoop.Core.TorusRegularLevel

/-!
# The moved data of the torus and the minimal configuration of the averages

Two consequences of `thm:minimiser` and `thm:background-field` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) for the minimal configurations `U_p(W)` of the torus
(`torusBackground`):

* `U_p(W)` has the data `W`: `M^p U_p(W) = W`, so that `U_p(W)` is the minimal configuration of
  its averages, `U_p(M^p U_p(W)) = U_p(W)` (`def:minimal`, `thm:minimiser`(i));
* the data `e^{iB}W` of a small move of regular data `W` are regular with the constant `a^v_1`
  (`thm:background-field`(iii)).

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_torusBackground`,
  `CoreLean.WilsonLoop.torusAverageMinimiser_torusBackground`: `M^p U_p(W) = W` and
  `U_p(M^p U_p(W)) = U_p(W)` for data regular with `a^v_1`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isRegularData_ofLayer_move`: the moved data are
  regular with `a^v_1`.

## References

* Core `def:minimal`, `thm:minimiser`(i), `thm:background-field`(iii).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

section Average

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

omit [NeZero N] in
/-- **`U_p(W)` has the data `W`** (Core, `def:minimal`, `thm:minimiser`(i)): if `thm:minimiser`
holds on the torus sequence of the order `p` and the data `W` are regular with `a^v_1 ≥ 0`, the
averages of `U_p(W)` are `W`: `U_p(W)` is minimal in `𝔘(a^v_0) ∩ 𝔙(W)`
(`isMinimal_torusBackground`). -/
theorem fieldAverage_torusBackground (hRM : 2 * S.L ≤ R * S.L ^ e) {a₀v a₁v B₃ : ℝ} {p : ℕ}
    (hp : p ≤ S.k)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) a₁v) :
    fieldAverage S hr p hp (torusBackground hr hG S e he R a₀v a₁v p hp W) = W := by
  have h := (DomainSeq.torus_mem_fieldsWithData_univ_iff hr).1
    (isMinimal_torusBackground hRM hp H ha₁ hW).1.2
  rwa [SupportField.extend_restrict_univ, Data.ofLayer_same] at h

omit [NeZero N] in
/-- **`U_p(W)` is the minimal configuration of its averages** (Core, `def:minimal`,
`thm:minimiser`(i)): `U_p(M^p U_p(W)) = U_p(W)` (`fieldAverage_torusBackground`). -/
theorem torusAverageMinimiser_torusBackground (hRM : 2 * S.L ≤ R * S.L ^ e) {a₀v a₁v B₃ : ℝ}
    {p : ℕ} (hp : p ≤ S.k)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) a₁v) :
    torusAverageMinimiser hr hG S e he R a₀v a₁v p hp
        (torusBackground hr hG S e he R a₀v a₁v p hp W) =
      torusBackground hr hG S e he R a₀v a₁v p hp W := by
  rw [torusAverageMinimiser, fieldAverage_torusBackground hRM hp H ha₁ hW]

end Average

namespace MinimiserConstants

variable (hG L) in
/-- **The moved data of the torus are regular** (Core, `thm:background-field`(iii): `V_B` is
regular with `C'_d ε₁ ≤ a^v_1`): for a connected group there is a number `M_c`, depending on `L`
and `G` only, such that at numbers `K` at which `thm:minimiser` holds there is a threshold `c > 0`
for which, on every torus sequence of an order `p` which fits `K`, with `M ≥ M_c` and `R ≥ 27`,
the data `e^{iB}W` of a field `W` of `T^{(p)}` whose data are regular with `ε ≤ c`, moved by `B`
with values in `𝔤` and `‖B‖_∞ ≤ c`, are regular with the constant `a^v_1`
(`exists_backgroundField_isMinimal` at the minimal configuration `U_p(W)`). -/
theorem exists_isRegularData_ofLayer_move [ConnectedSpace G.carrier] :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) {K : MinimiserConstants G r L},
      K.IsMinimalOrbit hr hG → ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {p : ℕ} (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      Mc ≤ S.L ^ e → 27 ≤ R →
      ∀ {W : GField G (S.cellNum p)} {ε : ℝ}, ε ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) ε →
      ∀ (B : Form1 N (S.cellNum p)) (hB : ∀ μ x, B μ x ∈ G.lie), ‖B‖ ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ
        (Data.ofLayer p (W.move B hB)) K.a₁v := by
  obtain ⟨Mc, _B₆, -, Cd, hCd, Cd', hCd', hgen⟩ := exists_backgroundField_isMinimal hG L
  refine ⟨Mc, fun {r} hr {K} h ↦ ?_⟩
  obtain ⟨c, hc, hgen⟩ := hgen hr h
  have ha : K.a₁v / Cd' ≤ K.a₁v := div_le_self K.a₁v_pos.le hCd'
  refine ⟨min c (K.a₁v / Cd'), lt_min hc (div_pos K.a₁v_pos (by linarith)),
    fun {S e he R} _ {p} hp hfit hMc hR W ε hε hW B hB hBc ↦ ?_⟩
  have hMO := h.minimalOrbit_univ hfit
  have hU := isMinimal_torusBackground (Fits.two_mul_L_le hfit) hp hMO K.a₁v_pos.le
    (hW.mono ((hε.trans (min_le_right _ _)).trans ha))
  have hB' : ∀ j b, ‖LieSpace.val ((Pi.single p fun b ↦ LieSpace.mk (B b.1 b.2) (hB b.1 b.2) :
      (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) j b)‖ ≤ ‖B‖ := fun j b ↦ by
    rcases eq_or_ne j p with rfl | hj
    · simp only [Pi.single_eq_same, LieSpace.val_mk]
      exact (norm_le_pi_norm (B b.1) b.2).trans (norm_le_pi_norm B b.1)
    · simp [Pi.single_eq_of_ne hj]
  have hreg := (hgen _ hfit hMc hR (hε.trans (min_le_left _ _)) hW hU _ hB'
    (hBc.trans (min_le_left _ _))).1
  rw [Data.expMul_single_ofLayer] at hreg
  refine hreg.mono ?_
  rw [← le_div_iff₀' (by linarith)]
  exact max_le (hε.trans (min_le_right _ _))
    ((div_le_self (norm_nonneg _) hCd).trans (hBc.trans (min_le_right _ _)))

end MinimiserConstants

end CoreLean.WilsonLoop
