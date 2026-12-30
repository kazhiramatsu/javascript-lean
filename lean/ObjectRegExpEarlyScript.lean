import ObjectRegExpEarlyShape
import ObjectRegExpRangeInvalid

/-! A syntax fault is a proved member of a grammar family with
complete source equality. Failure to recognize a script has no role
in establishing an early error. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEarlyEscape
open Values (Text)

def parse (s : Text) : Option Shape := do
  let 47::tail := s | none
  let x ← guessBody (tail.take (tail.length - 2))
  guard (x.accepts && decide (s = x.script))
  return x

structure Recognized (s : Text) (x : Shape) : Prop where
  spelled : s = x.script
  grammar : x.accepts = true

theorem parsed (ok : parse s = some x) : Recognized s x := by
  unfold parse at ok
  split at ok
  next =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,good,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨legal,exact⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded good)
    exact ⟨of_decide_eq_true exact,legal⟩
  next => cases ok

def rejects (s : Text) := (parse s).any Shape.bad

def Rejected (s : Text) := ∃ x, parse s = some x ∧ Recognized s x ∧ Fault x

theorem rejected : rejects s = true ↔ Rejected s := by
  constructor
  · intro ok
    unfold rejects at ok
    cases hit : parse s with
    | none => rw [hit] at ok;cases ok
    | some x =>
      rw [hit] at ok
      exact ⟨x,hit,parsed hit,fault_iff.mp ok⟩
  · rintro ⟨x,hit,_,reason⟩
    rw [rejects,hit]
    exact fault_iff.mpr reason

end JsProof.Objects.RegExpEarlyEscape
