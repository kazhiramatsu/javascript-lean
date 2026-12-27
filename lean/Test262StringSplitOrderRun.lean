import Test262StringSplitEffect

/-! Complete observations of a populated result, a caught string value,
or a fresh Test262Error. An assertion about an exception always requires
the method itself to finish abruptly. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplitOrder
open Objects
open StringScripts (World getter)
open PrimitiveHome (key)

def observe (h : World) : Result → Expected → Bool
  | .normal xs,.fields ref => decide (xs = ref) && (StringSplit.create h xs).isSome
  | .throwValue (.primitive (.text s)),.caught t => decide (s = t)
  | .throwValue (.object i),.error =>
    match StringScripts.lookup h i (key "constructor") with
    | some (.normal (.object 5),_) => true
    | _ => false
  | _,_ => false

inductive Observed (h : World) : Result → Expected → Prop where
  | normal : StringSplit.Created h xs i t → Observed h (.normal xs) (.fields xs)
  | caught : Observed h (.throwValue (.primitive (.text s))) (.caught s)
  | error : Get getter h i (key "constructor") (.object i) 3 (.normal (.object 5),t) →
      Observed h (.throwValue (.object i)) .error

theorem observed (ok : observe h result expected = true) : Observed h result expected := by
  unfold observe at ok
  split at ok
  next xs ref =>
    obtain ⟨eq,ready⟩ := (Bool.and_eq_true ..).mp ok
    cases of_decide_eq_true eq
    cases hit : StringSplit.create h xs with
    | none => rw [hit] at ready;cases ready
    | some out =>
      obtain ⟨i,t⟩ := out
      exact .normal (StringSplit.created hit)
  next => cases of_decide_eq_true ok;exact .caught
  next =>
    split at ok
    next hit => exact .error (StringScripts.lookup_iff.mp hit)
    next => cases ok
  next => cases ok

def check (p : Program) :=
  match run p with
  | some (log,result) => observe log.heap result p.expected
  | none => false

def Verified (p : Program) :=
  ∃ log result, Ran p log result ∧ Observed log.heap result p.expected

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next log result hit => exact ⟨log,result,ran hit,observed ok⟩
  next => cases ok

end JsProof.Test262.StringSplitOrder
