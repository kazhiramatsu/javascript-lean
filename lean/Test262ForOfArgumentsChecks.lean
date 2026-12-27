import Test262ForOfArgumentsAliasing

/-!
Checking requires every comparison and the final assertion. The
aliasing cases admit exact necessary and sufficient conditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
def check (p : Program) : Bool :=
  match execute p with
  | none => false
  | some (xs,_) => xs.all Visit.ok && decide (xs.length = p.count)

def Proven (p : Program) : Prop :=
  ∃ xs t, History p xs t ∧ (∀ v ∈ xs, v.value = v.rhs) ∧ xs.length = p.count

theorem check_iff {p} : check p = true ↔ Proven p := by
  constructor
  · intro h
    rw [check] at h
    cases computed : execute p with
    | none => rw [computed] at h; cases h
    | some out =>
      obtain ⟨xs,t⟩ := out
      rw [computed] at h
      change (xs.all Visit.ok && decide (xs.length = p.count)) = true at h
      rw [Bool.and_eq_true] at h
      have ok := h
      exact ⟨_,_,history_iff.mp computed,fun v hv =>
        of_decide_eq_true ((Values.checked_all ..).mp ok.1 v hv),of_decide_eq_true ok.2⟩
  · rintro ⟨xs,t,h,all,count⟩
    rw [check,history_iff.mpr h]
    dsimp only
    rw [Bool.and_eq_true]
    exact ⟨(Values.checked_all ..).mpr fun v hv => decide_eq_true (all v hv),decide_eq_true count⟩

theorem Proven.exact {p} (ok : Proven p) :
    ∃ xs t, execute p = some (xs,t) ∧ (∀ v ∈ xs, v.value = v.rhs) ∧
      p.invocation.actuals.length = p.count ∧ xs.length = p.count ∧ t.Length p.count := by
  obtain ⟨xs,t,h,all,count⟩ := ok
  obtain ⟨bound,_,len⟩ := h.complete
  rw [Nat.zero_add,count] at bound
  rw [← bound] at len
  exact ⟨xs,t,history_iff.mpr h,all,bound.symm,count,len⟩

theorem three_iff {p : Program} {a b c x y z : Atom} {t} (count : p.count = 3)
    (trace : History p [⟨a,x⟩,⟨b,y⟩,⟨c,z⟩] t) :
    check p = true ↔ a = x ∧ b = y ∧ c = z := by
  rw [check,history_iff.mpr trace,count]
  change (decide (a=x) && (decide (b=y) && (decide (c=z) && true)) && true) = true ↔ _
  rw [Bool.and_true,Bool.and_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]

theorem sloppy_iff (a b c x y z : Atom) :
    check (exampleCall false a b c x y z) = true ↔ a = x ∧ c = y ∧ num 1 = z :=
  three_iff rfl (aliasing_sloppy ..)

theorem strict_iff (a b c x y z : Atom) :
    check (exampleCall true a b c x y z) = true ↔ a = x ∧ b = y ∧ c = z :=
  three_iff rfl (aliasing_strict ..)

end JsProof.Test262.ForOf.Arguments
