import Test262RegExpMatchTrigger
import Test262StringIterationError

/-! The asserted constructor is consulted only after an actual abrupt
completion. A normal result or unsupported operation cannot satisfy
assert.throws. A failure before construction remains independent of any
later choice of constructor body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchError
open Objects
open RegExpMatch
open StringScripts (World)
open StringIterationError (matchesError Observed observed)

abbrev Answer := Objects.Completion RegExpMatchAll.Result

def erase : Answer → Objects.Completion Strings.Iteration.Cursor
  | .throwValue e => .throwValue e
  | .typeError => .typeError
  | .normal _ => .normal .completed

def execute (p : Program) : Option World := do
  let (site,arg) ← prepare p.input
  let (c,t) ← site.execute build arg
  matchesError p.harness t (erase c)

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ site arg c t u, prepare p.input = some (site,arg) ∧
    site.Executed build arg (c,t) ∧ Observed p.harness t (erase c) u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨site,arg⟩,setup,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨c,t⟩,ran,finish⟩ := Assign.bind_some_iff.mp rest
    exact ⟨site,arg,c,t,u,setup,Site.executed ran,observed finish⟩

theorem Verified.abrupt (ok : Verified p) :
    ∃ site arg c t, prepare p.input = some (site,arg) ∧ site.Executed build arg (c,t) ∧
      (c = .typeError ∨ ∃ e, c = .throwValue (.object e)) := by
  obtain ⟨site,arg,c,t,u,setup,ran,error⟩ := ok
  refine ⟨site,arg,c,t,setup,ran,?_⟩
  generalize p.harness = yes at error
  cases c with
  | normal => cases error
  | typeError => exact .inl rfl
  | throwValue v =>
    cases v with
    | primitive | symbol => cases error
    | object i => exact .inr ⟨i,rfl⟩

end JsProof.Test262.RegExpMatchError
