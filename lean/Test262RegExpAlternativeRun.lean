import Test262RegExpAlternativeCall

/-! A normal sequence of literal calls. All arguments and all assertions
in the script must be accounted for on the same heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAlternative
open Objects
open StringScripts (World)

abbrev Program := List Row

def execute : Program → World → Option World
  | [],h => some h
  | a :: tail,h => (step a h).bind (execute tail)

inductive Executed : Program → World → World → Prop where
  | nil : Executed [] h h
  | cons : Step a h u → Executed as u t → Executed (a :: as) h t

theorem executed (ok : execute p h = some t) : Executed p h t := by
  induction p generalizing h with
  | nil => cases ok;exact .nil
  | cons a tail ih =>
    rw [execute] at ok
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (execute p initial).isSome
def Verified (p : Program) := ∃ t, Executed p initial t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p initial with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,executed hit⟩

end JsProof.Test262.RegExpAlternative

