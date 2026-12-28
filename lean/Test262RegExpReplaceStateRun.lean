import Test262RegExpReplaceStateCall

/-! A successful assertion, including an expected throw, passes
the post-call heap to subsequent statements. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplaceState
open RegExpClosures (Frame)
open RegExpAttributes (initial)
abbrev Program := List Statement

def run : Frame → Program → Option Frame
  | x,[] => some x
  | x,s :: rest => (step x s).bind fun y => run y rest

inductive Script : Frame → Program → Frame → Prop where
  | nil : Script x [] x
  | cons : Step x s t → Script t rest y → Script x (s :: rest) y

theorem executed (ok : run x p = some y) : Script x p y := by
  induction p generalizing x with
  | nil => cases ok;exact .nil
  | cons s rest ih =>
    rw [run] at ok
    obtain ⟨t,first,last⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ y, Script initial p y

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run initial p with
  | none => rw [check,hit] at ok;cases ok
  | some y => exact ⟨y,executed hit⟩

end JsProof.Test262.RegExpReplaceState
