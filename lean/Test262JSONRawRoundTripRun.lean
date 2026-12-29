import Test262JSONRawRoundTripEmit

/-! End-to-end scalar recovery and object serialization. The same
exact integer must pass both assertions. A rounded Number is retained
separately, so a successful check never presumes an exact Number cast. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawRoundTrip
open Values (Text Number)
open Objects.Assign (bind_some_iff)

structure Program where
  name : String
  delta : Int
  expected : Text
  deriving Repr, Lean.ToExpr

def run (p : Program) : Option Number := do
  let z ← exact p.delta
  let xs := BigIntRadix.render 10 z
  let (n,decoded) ← readBack xs
  guard (decide (decoded = z))
  let (.normal (some ys),_) ← serialize p.name z | none
  guard (decide (ys = p.expected))
  return n

def check (p : Program) := (run p).isSome

def Verified (p : Program) : Prop :=
  ∃ xs n, let z := 9007199254740991 + p.delta
          BigIntConversion.Called (.primitive (.number base)) (.value 9007199254740991) ∧
          BigIntRadix.Spells 10 z xs ∧ Recovered xs n z ∧ Serialized p.name z p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run p with
  | none => rw [ran] at ok;cases ok
  | some n =>
    unfold run at ran
    obtain ⟨z,added,ran⟩ := bind_some_iff.mp ran
    obtain ⟨init,same⟩ := exact_sum added
    obtain ⟨⟨approx,decoded⟩,parsed,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,test,ran⟩ := bind_some_iff.mp ran
    have restoredValue := of_decide_eq_true (ModuleJSON.acceptedGuard test)
    obtain ⟨⟨result,u⟩,written,ran⟩ := bind_some_iff.mp ran
    cases result with
    | normal value =>
      cases value with
      | some ys =>
        obtain ⟨_,test,_⟩ := bind_some_iff.mp ran
        have encoded := of_decide_eq_true (ModuleJSON.acceptedGuard test)
        rw [restoredValue] at parsed
        rw [encoded] at written
        subst z
        exact ⟨_,_,init,(BigIntRadix.render_iff ⟨by decide,by decide⟩).mp rfl,
          recovered parsed,serialized written⟩
      | none => cases ran
    | _ => cases ran

end JsProof.Test262.JSONRawRoundTrip
