module

public import CoreLean.WilsonLoop.Core.OneLoopMixedJet
public import CoreLean.WilsonLoop.Core.VertexFamilyGerm

/-!
# Mixed jets of families of operators which vanish at `0`

Only the vertices of a family `F(x, y)` of operators with `F(0, 0) = 0` matter, and then the degree
at `0` and the cost of an insertion may be exchanged, as for the vertex families
(`IsOneLoopVertexFamily.mono_of_apply_zero`).  In the composites with such a family the degree at
`0` may be negative.  This is how the brackets with the current, which cost nothing, make up for
the gauge parameter `D⁺`, of the degree `1` (Supplement `S-prop:current-terms`(d)).

## Main statements

* `IsOneLoopMixedJet.mono_of_apply_zero`, `IsOneLoopMixedJet.comp_of_nonneg_or_apply_zero`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

variable {D D' D'' E E₀ E₀' E₀'' V₀ V₀' V₀'' : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀''] [FiniteDimensional ℝ E₀'']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀'] [AddCommGroup V₀'']
  [Module ℂ V₀''] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {e₀'' : RealForm E₀'' V₀''}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀'')}
  {w w' κ κ' M M' : ℝ}

omit [FiniteDimensional ℝ E₀'] in
/-- A family which vanishes at `0` on the large tori may be replaced, near `0` on the large tori, by
one which vanishes at `0` on all of them. -/
theorem IsOneLoopVertexFamily.exists_apply_zero {A : ∀ a, Site (K a) →
      (Fin 4 × Site (K a) → E) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) :
    ∃ A' : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
        PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀',
      IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A' w κ M ∧ (∀ a q, A' a q 0 = 0) ∧
        ∀ᶠ a in l, A' a = A a := by
  classical
  have he : ∀ᶠ a in l, (if ∀ q, A a q 0 = 0 then A a else 0) = A a :=
    h0.mono fun a ha ↦ ite_eq_left ha
  refine ⟨_, hA.congr_of_eventuallyEq (he.mono fun a ha q ↦ .of_eq (congrFun ha.symm q)),
    fun a q ↦ ?_, he⟩
  beta_reduce
  split_ifs with h
  · exact h q
  · rfl

namespace IsOneLoopMixedJet

variable {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}

omit [FiniteDimensional ℝ E₀'] in
/-- The vertex family of a family which vanishes at `0` may be chosen to vanish there. -/
private theorem exists_family_apply_zero (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, F a q 0 = 0) (μ ν : Fin 4) :
    ∃ A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
        PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀',
      IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M ∧ (∀ a q, A a q 0 = 0) ∧
        ∀ᶠ a in l, ∀ q,
          MixedJetEq (fun p ↦ F a q (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
            fun p ↦ A a q (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2) := by
  obtain ⟨A, hA, hd⟩ := h μ ν
  obtain ⟨A', hA', h0', he⟩ := hA.exists_apply_zero ((hd.and h0).mono fun a ha q ↦ by
    simpa [Prod.mk_zero_zero, ha.2 q] using (ha.1 q).apply_zero.symm)
  exact ⟨A', hA', h0', (hd.and he).mono fun a ha q ↦ by rw [ha.2]; exact ha.1 q⟩

omit [FiniteDimensional ℝ E₀'] in
/-- **The degrees of a family which vanishes at `0`**: only those of its vertices matter, `w + κ`
for one insertion and `w + 2κ` for two.  The degree at `0` may be negative. -/
theorem mono_of_apply_zero (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, F a q 0 = 0) (h₁ : w + κ ≤ w' + κ') (h₂ : w + 2 * κ ≤ w' + 2 * κ') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w' κ' M := fun μ ν ↦ by
  obtain ⟨A, hA, h0', hd⟩ := h.exists_family_apply_zero h0 μ ν
  exact ⟨A, hA.mono_of_apply_zero (.of_forall h0') h₁ h₂, hd⟩

variable [FiniteDimensional ℝ E]

/-- **The mixed jet of a composite**: the degree of a factor which vanishes at `0` may be
negative. -/
theorem comp_of_nonneg_or_apply_zero {Γ : ∀ a, Site (K a) →
      (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopMixedJet l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hF : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w' κ M')
    (hw : 0 ≤ w ∨ ∀ᶠ a in l, ∀ q, Γ a q 0 = 0) (hw' : 0 ≤ w' ∨ ∀ᶠ a in l, ∀ q, F a q 0 = 0)
    {v : ℝ} (hv : w + w' = v) :
    IsOneLoopMixedJet l c c'' e₀ e₀'' ρ τ (fun a q p ↦ Γ a q p ∘L F a q p) v κ (6 * M * M') :=
  fun μ ν ↦ by
  obtain ⟨A, hA, hd, h0⟩ : ∃ A, IsOneLoopVertexFamily l c' c'' e₀' e₀'' σ τ A w κ M ∧
      (∀ᶠ a in l, ∀ q, MixedJetEq
        (fun p ↦ Γ a q (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
        fun p ↦ A a q (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)) ∧
      (0 ≤ w ∨ ∀ᶠ a in l, ∀ q, A a q 0 = 0) := by
    rcases hw with hw | hw
    · exact (hΓ μ ν).imp fun _ h ↦ ⟨h.1, h.2, .inl hw⟩
    · exact (hΓ.exists_family_apply_zero hw μ ν).imp fun _ h ↦ ⟨h.1, h.2.2, .inr (.of_forall h.2.1)⟩
  obtain ⟨A₁, hA₁, hd₁, h0₁⟩ : ∃ A, IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w' κ M' ∧
      (∀ᶠ a in l, ∀ q, MixedJetEq
        (fun p ↦ F a q (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
        fun p ↦ A a q (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2)) ∧
      (0 ≤ w' ∨ ∀ᶠ a in l, ∀ q, A a q 0 = 0) := by
    rcases hw' with hw | hw
    · exact (hF μ ν).imp fun _ h ↦ ⟨h.1, h.2, .inl hw⟩
    · exact (hF.exists_family_apply_zero hw μ ν).imp fun _ h ↦ ⟨h.1, h.2.2, .inr (.of_forall h.2.1)⟩
  exact ⟨_, hA.comp_of_nonneg_or_apply_zero hA₁ h0 h0₁ hv,
    (hd.and hd₁).mono fun a ha q ↦ (ha.1 q).clm_comp (ha.2 q)⟩

omit [FiniteDimensional ℝ E₀'] [FiniteDimensional ℝ E] in
/-- The mixed jet depends on the family only through its values. -/
theorem congr {F₁ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M) (hF : ∀ a q p, F a q p = F₁ a q p) :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F₁ w κ M :=
  (funext fun a ↦ funext fun q ↦ funext (hF a q) : F = F₁) ▸ h

end IsOneLoopMixedJet

end CoreLean.WilsonLoop
