module

public import CoreLean.WilsonLoop.Core.BondPathFollowing
public import CoreLean.WilsonLoop.Core.FinerGeometry

/-!
# The two notions of a path of bonds in a set

`BondPathIn P m x z` (`Core/BondPathFollowing.lean`) and `LReach W 0 m x z`
(`Core/FinerGeometry.lean`) both say that a path of at most `m` bonds joins `x` to `z` in a set of
sites.  The first asks for the beginning `x` as well, which matters for the empty path only.

## Main statements

* `CoreLean.WilsonLoop.bondPathIn_iff_lReach`: the relation of the two.
* `CoreLean.WilsonLoop.BondPathIn.symm`: a path can be run backwards.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Transports LatticePaths

variable {n : ℕ} {P : Site n → Prop} {m : ℕ} {x z : Site n}

/-- **A path in the set of the sites with the property `P`** is a path from a site of this set in
the sense of `LReach`, with the translation `0`. -/
theorem bondPathIn_iff_lReach : BondPathIn P m x z ↔ P x ∧ LReach {y | P y} 0 m x z := by
  have key : ∀ (γ : List (Bond n)) (x : Site n), P x → IsPath x γ → (∀ b ∈ γ, P b.plus) →
      ∀ b ∈ γ, P b.site := fun γ ↦ by
    induction γ with
    | nil => simp
    | cons c γ ih =>
      rintro x hx ⟨rfl, hγ⟩ h
      have hc := List.forall_mem_cons.1 h
      exact List.forall_mem_cons.2 ⟨hx, ih _ hc.1 hγ hc.2⟩
  refine and_congr_right fun hx ↦ exists_congr fun γ ↦ and_congr_right fun hγ ↦
    and_congr_right fun _ ↦ and_comm.trans (and_congr_left fun _ ↦ ?_)
  exact ⟨fun h b hb ↦ by simpa [h b hb] using key γ x hx hγ h b hb, fun h b hb ↦ (h b hb).2.1⟩

variable [NeZero n] in
/-- A path of bonds can be run backwards. -/
theorem BondPathIn.symm (h : BondPathIn P m x z) : BondPathIn P m z x := by
  refine bondPathIn_iff_lReach.2 ⟨?_, (bondPathIn_iff_lReach.1 h).2.symm⟩
  obtain ⟨hx, γ, -, rfl, -, hγ⟩ := h
  rcases List.eq_nil_or_concat γ with rfl | ⟨γ, b, rfl⟩
  · exact hx
  · simpa [pend_append, pend] using hγ b (by simp)

end WilsonLoop

end CoreLean

end
