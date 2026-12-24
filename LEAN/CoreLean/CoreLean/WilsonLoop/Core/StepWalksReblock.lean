module

public import CoreLean.RetainedUnitReblockTransfer
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WilsonLoop.Core.WalkTermFamilyProduct

/-!
# The walk families of a step at a smaller block size of its sequence

Upstream's families of the resolvents of the unit lattice ask for `10 M < L^{m_T}` of the sequence
of the step, `M = L^{m_M}`, which a step as in the Core need not satisfy (`IsWalkStep`; the torus
may be one block).  The objects of the step (`Γ_S`, `𝖻^*(𝒪)`, the coordinate settings) do not depend
on the block size `M` (for `Γ_S` this is a theorem, by upstream's comparison of the operators), and
the sequence of the walks, with the block size `M_w`, has the separation `RM/M_w`.  So the sequence
`S` of the step can be replaced by the same sequence with a smaller block size `L^m`, `m_w ≤ m`, and
the separation `R L^{m_M - m}` (upstream's `retainedBaseReblock`): the two sequences of the walks
are equal.  They are not equal by definition, their separations being
`R L^{m_M - m} L^{m - m_w}` and `R L^{m_M - m_w}`; the theorems of this file carry the families
along this equality.  The lower bounds of the block size `L^{m_M - 2}` are those of `M` with the
factor `L²`.

## Main statements

* `gammaS_retainedBaseReblock`: `Γ_S` is the same for the two sequences of the step.
* `IsWalkStep.ten_mul_pow_sub_two_lt`: `10 L^{m_M - 2} < L^{m_T}` at a step as in the Core with
  `L ≥ 4`; `IsWalkStep.add_two_le_mM` gives `m_w ≤ m_M - 2`.
* `IsDataParamFamilyOn.exists_of_reblock`: a family for the sequence with the block size `L^m`
  gives one for the sequence of the step, with the same constants, which expands operators in the
  same relation to the quadruple and the coordinate setting.
* `IsSecondEntryWalks.exists_of_reblock`, `IsShiftedResolventWalksOn.exists_of_reblock`: the cases
  of the families of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` and of the shifted resolvents of `Γ_S(𝐔, 𝐉)`.

## References

* Core, `def:step-setting`, `def:unit-form`, `def:unit-walks`(iii), `def:parameter-operators`(i),
  `lem:unit-inverse-walks`(iv), `lem:unit-second-entry`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkFamilies WalkLocal
  RetainedUnit MultiscaleAverages

/-- **The block size `L^{m_M - 2}` is small in the torus** at a step as in the Core. -/
theorem IsWalkStep.ten_mul_pow_sub_two_lt {L mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}
    (h : IsWalkStep L mw ϱ Rw S n) (hL : 4 ≤ L) : 10 * S.L ^ (S.mM - 2) < S.L ^ S.mT := by
  have hSL : 4 ≤ S.L := h.L_eq ▸ hL
  have h2 : 2 ≤ S.mM := (Nat.le_add_left _ _).trans h.add_two_le_mM
  calc 10 * S.L ^ (S.mM - 2) < S.L ^ 2 * S.L ^ (S.mM - 2) :=
        Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos S.Lpos _)
    _ = S.L ^ S.mM := by rw [← pow_add, Nat.add_sub_cancel' h2]
    _ ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.Lpos S.mM_le

/-! ### `Γ_S` does not depend on the block size of the sequence of the step -/

section GammaS

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) {m : ℕ}
  (hm : m ≤ S.mM) (hCm : RetainedBaseCells S m)

section

variable (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
  (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
  (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)

/-- The operator `(QG₁Q^*)^{-1} - 𝖺` of `def:unit-form` does not depend on the block size of the
sequence of the step. -/
theorem firstOp_retainedBaseReblock :
    firstOp hG (retainedBaseReblock S m hm hCm) n ΩD U J = firstOp hG S n ΩD U J := by
  have h := congrArg (retainedLayerInverseL (S := oldSeq S n) hG ΩD U)
    (reblock_dirichletG1 hG (oldSeq S n) m hm (retained_base_cells hm) ΩD U J)
  exact congrArg (fun K : Module.End ℂ (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) ↦
    K - ConcretePairing.mulW (fun c : LBond (oldSeq S n) ↦ (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)) h

/-- The form of the unit lattice (`eq:unit-form`) does not depend on the block size of the sequence
of the step. -/
theorem unitBil_retainedBaseReblock (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBil hG (retainedBaseReblock S m hm hCm) n ΩD U J σ B B' = unitBil hG S n ΩD U J σ B B' := by
  have h₁ := LinearMap.congr_fun (firstOp_retainedBaseReblock hG S n hm hCm ΩD U J) (embB S n B')
  have h₂ := LinearMap.congr_fun
    (reblock_dirichletH1 hG (oldSeq S n) m hm (retained_base_cells hm) ΩD U J)
    (embB S n (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))
  exact congrArg₂ (fun x y ↦ pairLB (oldSeq S n) N (embB S n B) x -
    2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) y J + G2bil S n σ.Vref B B') h₁ h₂

/-- **`Γ_S(𝐔, 𝐉)` does not depend on the block size and the separation of the sequence of the step**
(Core, `def:unit-form`, `def:unit-walks`(iii)), from upstream's comparison of the operators of
`def:landau-operators` for the two sequences (`reblock_dirichletG1`, `reblock_dirichletH1`). -/
theorem gammaS_retainedBaseReblock (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    GammaS hG (retainedBaseReblock S m hm hCm) n ΩD U J σ Sb = GammaS hG S n ΩD U J σ Sb := by
  have h : unitBilL hG (retainedBaseReblock S m hm hCm) n ΩD U J σ = unitBilL hG S n ΩD U J σ :=
    LinearMap.ext₂ fun B B' ↦ unitBil_retainedBaseReblock hG S n hm hCm ΩD U J σ B B'
  unfold GammaS GammaSL
  rw [h]
  rfl

end

end GammaS

/-! ### The sequence of the walks as a function of its separation -/

/-- The condition on the separation `r` of a sequence (the field `SeqDom.sep`). -/
private def IsSeparation (T : SeqDom) (r : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < T.k → (T.Ω j)ᶜ.Nonempty → (T.Ω (j + 1)).Nonempty →
    ((r * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k j < setDist (T.Ω j)ᶜ (T.Ω (j + 1))

/-- The sequence `T` with the separation `r`. -/
private def withSeparation (T : SeqDom) (r : ℕ) (hr : 1 ≤ r) (hs : IsSeparation T r) : SeqDom where
  __ := T
  R := r
  one_le_R := hr
  sep := hs

/-- A property of the sequence `T` with a separation `r` holds for `T`, if `r` is that of `T`. -/
private theorem of_separation_eq {T : SeqDom} {P : ∀ r, 1 ≤ r → IsSeparation T r → Prop} {r : ℕ}
    (hr : r = T.R) (h₁ : 1 ≤ r) (hs : IsSeparation T r) (h : P r h₁ hs) :
    P T.R T.one_le_R T.sep := by
  subst hr
  exact h

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw m RW : ℕ}
  {hm : m ≤ S.mM} {hCm : RetainedBaseCells S m} {d : WalkNumbers} {γ β aw rM : ℝ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

omit [NeZero N] in
/-- The two sequences of the walks have the same separation. -/
private theorem reblock_separation_eq (hwm : mw ≤ m) (hm : m ≤ S.mM) :
    S.R * S.L ^ (S.mM - m) * S.L ^ (m - mw) = S.R * S.L ^ (S.mM - mw) := by
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-! ### The families -/

omit [NeZero N] in
/-- **A family for the walks of a step from a smaller block size of the sequence of the step**
(`lem:unit-second-entry`, `thm:unit-lattice`(v)).  Let `E x 𝐔 𝐉 σ X` be a relation between a
parameter `x`, a configuration, a form, a coordinate setting of the step and an operator `X` on the
data.  If the sequence of the step with the block size `L^m`, `m_w ≤ m ≤ m_M`, has a family with
`IsDataParamFamilyOn` on `𝔔_{ΓX}` which at the quadruples of `thm:walks` is an expansion of an
operator in the relation `E`, so has the sequence of the step, with the same constants. -/
theorem IsDataParamFamilyOn.exists_of_reblock {s : Set ℝ} {B : ℝ → ℝ} {δ : ℝ}
    {E : ℝ → Config N (SequenceAverages.N0 (oldSeq S n)) →
      Form1 N (SequenceAverages.N0 (oldSeq S n)) → CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n →
      ((LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)) → Prop} (hwm : mw ≤ m)
    (H : ∀ hmw hC hM hR (hD : GridDirichlet
        (retainedBaseReblock (oldSeq (retainedBaseReblock S m hm hCm) n) mw hmw hC) hM hR Set.univ),
      ∃ F : DataParamFamily hD RW N, IsDataParamFamilyOn (S := retainedBaseReblock S m hm hCm)
        hG Sb (d.qGamX G hM hR n γ β) s B δ F ∧
        ∀ x ∈ s, ∀ Φ, IsWalkQuad (S := retainedBaseReblock S m hm hCm) G hD RW
          (d.qGamX G hM hR n γ β) aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
            ∃ X, E x Φ.U Φ.J σ X ∧ (F.eval x).IsExpansion Φ X)
    {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw} {hM hR}
    (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ) :
    ∃ F : DataParamFamily hD RW N,
      IsDataParamFamilyOn hG Sb (d.qGamX G hM hR n γ β) s B δ F ∧
      ∀ x ∈ s, ∀ Φ, IsWalkQuad G hD RW (d.qGamX G hM hR n γ β) aw Φ →
        ∀ σ, IsStepCoord S n rM Φ.U σ → ∃ X, E x Φ.U Φ.J σ X ∧ (F.eval x).IsExpansion Φ X := by
  obtain ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩ := of_separation_eq
    (T := retainedBaseReblock (oldSeq S n) mw hmw hC)
    (P := fun r hr hs ↦ ∀ hM hR (hD : GridDirichlet
        (withSeparation (retainedBaseReblock (oldSeq S n) mw hmw hC) r hr hs) hM hR Set.univ),
      ∃ F : DataParamFamily hD RW N,
        (∀ x ∈ s, (F.eval x).IsFamily G (dataKind _) (dataKind _) (d.qGamX G hM hR n γ β)
          (B x) 0 δ) ∧
        (∀ x ∈ s, (F.eval x).MapsToOn (d.qGamX G hM hR n γ β)
          (SetLike.coe (lieCData hG (oldSeq S n))) (SetLike.coe (lieCData hG (oldSeq S n)))) ∧
        (∀ x ∈ s, (F.eval x).IsCompressedBy (restrS S n Sb) (restrS S n Sb)) ∧
        (∀ x ∈ s, (F.eval x).IsPairFunction G (d.qGamX G hM hR n γ β)) ∧
        (∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) ∧
        ∀ x ∈ s, ∀ Φ, WalkFamilies.Admissible hD RW (d.qGamX G hM hR n γ β) Set.univ Φ →
          WalkConfig G (withSeparation (retainedBaseReblock (oldSeq S n) mw hmw hC) r hr hs)
            Set.univ aw Φ.U → IsFormQuad G Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
          ∃ X, E x Φ.U Φ.J σ X ∧ (F.eval x).IsExpansion Φ X)
    (reblock_separation_eq hwm hm)
    (retainedBaseReblock (oldSeq (retainedBaseReblock S m hm hCm) n) mw hwm hC).one_le_R
    (retainedBaseReblock (oldSeq (retainedBaseReblock S m hm hCm) n) mw hwm hC).sep
    (fun hM hR hD ↦ by
      obtain ⟨F, hF, hexp⟩ := H hwm hC hM hR hD
      exact ⟨F, fun x hx ↦ (hF.isDataFamilyOn x hx).isFamily,
        fun x hx ↦ (hF.isDataFamilyOn x hx).mapsToOn,
        fun x hx ↦ (hF.isDataFamilyOn x hx).isCompressedBy, hF.isPairFunction, hF.continuousOn,
        fun x hx Φ h₁ h₂ h₃ ↦ hexp x hx Φ ⟨h₁, h₂, h₃⟩⟩) hM hR hD
  exact ⟨F, ⟨fun x hx ↦ ⟨h₁ x hx, h₂ x hx, h₃ x hx⟩, h₄, h₅⟩,
    fun x hx Φ hΦ ↦ h₆ x hx Φ hΦ.admissible hΦ.walkConfig hΦ.isFormQuad⟩

/-- **`lem:unit-second-entry`(ii) from a smaller block size of the sequence of the step**: if the
sequence of the step with the block size `L^m`, `m_w ≤ m ≤ m_M`, has a family with
`IsSecondEntryWalks`, so has the sequence of the step, with the same constants. -/
theorem IsSecondEntryWalks.exists_of_reblock {B δ : ℝ} (hwm : mw ≤ m)
    (H : ∀ hmw hC hM hR (hD : GridDirichlet
        (retainedBaseReblock (oldSeq (retainedBaseReblock S m hm hCm) n) mw hmw hC) hM hR Set.univ),
      ∃ F : DataFamily hD RW N, IsSecondEntryWalks (S := retainedBaseReblock S m hm hCm) hG Sb
        (d.qGamX G hM hR n γ β) aw rM B δ F)
    {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw} {hM hR}
    (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ) :
    ∃ F : DataFamily hD RW N, IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) aw rM B δ F := by
  -- the family as one which does not depend on the parameter
  obtain ⟨F, hF, hexp⟩ := IsDataParamFamilyOn.exists_of_reblock (s := {0}) (B := fun _ ↦ B)
    (E := fun _ U J σ X ↦
      X = GammaS hG S n Set.univ U J σ Sb - GammaS hG S n Set.univ U 0 σ Sb) hwm
    (fun hmw hC hM hR hD ↦ by
      obtain ⟨F, hF⟩ := H hmw hC hM hR hD
      refine ⟨ParamWalkTermFamily.const F, ⟨fun _ _ ↦ hF.toIsDataFamilyOn,
        fun _ _ ↦ hF.isPairFunction, fun _ _ ↦ continuousOn_const⟩, fun _ _ Φ hΦ σ hσ ↦ ?_⟩
      have e J := gammaS_retainedBaseReblock hG S n hm hCm Set.univ Φ.U J σ Sb
      exact ⟨_, congrArg₂ (· - ·) (e Φ.J) (e 0), hF.isExpansion Φ hΦ σ hσ⟩) hD
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
  refine ⟨F.eval 0, ⟨hF.isDataFamilyOn 0 h0, hF.isPairFunction 0 h0, fun Φ hΦ σ hσ ↦ ?_⟩⟩
  obtain ⟨_, rfl, hX⟩ := hexp 0 h0 Φ hΦ σ hσ
  exact hX

/-- **The families of the shifted resolvents from a smaller block size of the sequence of the
step** (`lem:unit-second-entry`(iii), `thm:unit-lattice`(v)): if the sequence of the step with the
block size `L^m`, `m_w ≤ m ≤ m_M`, has a family with `IsShiftedResolventWalksOn`, so has the
sequence of the step, with the same constants.  This holds for every set `s` of parameters and every
shift `c`; the shift `0` and `s = [0, γ_r]` give the case of `IsResolventWalks`. -/
theorem IsShiftedResolventWalksOn.exists_of_reblock {s : Set ℝ} {c : ℝ → ℂ} {B : ℝ → ℝ} {δ : ℝ}
    (hwm : mw ≤ m)
    (H : ∀ hmw hC hM hR (hD : GridDirichlet
        (retainedBaseReblock (oldSeq (retainedBaseReblock S m hm hCm) n) mw hmw hC) hM hR Set.univ),
      ∃ F : DataParamFamily hD RW N, IsShiftedResolventWalksOn (S := retainedBaseReblock S m hm hCm)
        hG Sb (d.qGamX G hM hR n γ β) aw rM s c B δ F)
    {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw} {hM hR}
    (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ) :
    ∃ F : DataParamFamily hD RW N,
      IsShiftedResolventWalksOn hG Sb (d.qGamX G hM hR n γ β) aw rM s c B δ F := by
  obtain ⟨F, hF, hexp⟩ := IsDataParamFamilyOn.exists_of_reblock
    (E := fun x U J σ X ↦ ∃ Y, ContinuousLinearMap.IsInverseOn (restrS S n Sb)
      (SetLike.coe (lieCData hG (oldSeq S n)))
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ U J σ Sb) Y ∧
      X = Y - c x • restrS S n Sb) hwm
    (fun hmw hC hM hR hD ↦ by
      obtain ⟨F, hF⟩ := H hmw hC hM hR hD
      refine ⟨F, hF.toIsDataParamFamilyOn, fun x hx Φ hΦ σ hσ ↦ ?_⟩
      obtain ⟨Y, hY, hexp⟩ := hF.isExpansion x hx Φ hΦ σ hσ
      have e := gammaS_retainedBaseReblock hG S n hm hCm Set.univ Φ.U Φ.J σ Sb
      exact ⟨_, ⟨Y, (congrArg (fun A : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) ↦
        ContinuousLinearMap.IsInverseOn (restrS S n Sb) (SetLike.coe (lieCData hG (oldSeq S n)))
          ((x : ℂ) • restrS S n Sb + A) Y) e).mp hY, rfl⟩, hexp⟩) hD
  refine ⟨F, ⟨hF, fun x hx Φ hΦ σ hσ ↦ ?_⟩⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hX⟩ := hexp x hx Φ hΦ σ hσ
  exact ⟨Y, hY, hX⟩

end CoreLean.WilsonLoop
