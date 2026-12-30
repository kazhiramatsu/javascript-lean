import Test262DirectiveWriteDispatch

/-!
Exact postconditions over all three accessor forms, ordinary calls and
the duplicate-property initializer. A ReferenceError reaches the caller
before data can change, and its constructor is inherited in this realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number)

def aborts (a : Action) (strict : Bool) := strict && decide (a ≠ .duplicate)

def normal : Action → V
  | .direct => .undef
  | .getter => number 11
  | _ => next

def created (a : Action) := a.globals.put target (.fresh nilValue)

def updated (a : Action) : Object :=
  match a with
  | .duplicate => a.globals.put dataName (TopLevel.varProperty next)
  | .setter => (created a).put dataName (TopLevel.varProperty next)
  | _ => created a

def after (a : Action) (strict : Bool) : World :=
  if aborts a strict then (reference (called a)).2 else
  let h := if a = .duplicate then ((called a).allocate repeated).2 else called a
  h.setNode 0 (updated a)

def completion (a : Action) (strict : Bool) : Objects.Completion V :=
  if aborts a strict then .throwValue (.object 5) else .normal (normal a)

theorem runs (a : Action) (strict : Bool) :
    execute a strict = some (completion a strict,after a strict) := by
  cases a <;> cases strict <;> rfl

theorem trace (a : Action) (strict : Bool) :
    (after a strict).extra.events = (if a = .direct then [] else [event a]) ∧
    (after a strict).extra.unsupported = false ∧
    (after a strict).node 1 = some a.target := by
  cases a <;> cases strict <;> exact ⟨rfl,rfl,rfl⟩

theorem interrupt (fault : aborts a strict = true) :
    execute a strict = some (.throwValue (.object 5),after a strict) ∧
    (called a).node 5 = none ∧ (after a strict).node 5 = some exception ∧
    (after a strict).node 0 = some a.globals ∧
    Get noAccessor (after a strict) 5 (key "constructor") (.object 5) 2
      (.normal (.object 4),after a strict) := by
  rw [runs,completion,fault,after,fault]
  cases a <;> refine ⟨rfl,rfl,rfl,rfl,?_⟩ <;> apply get_iff.mpr <;> rfl

theorem skipped_save :
    execute .setter true = some (.throwValue (.object 5),after .setter true) ∧
    ((after .setter true).node 0).bind (·.own dataName) = some (TopLevel.varProperty old) ∧
    ((after .setter false).node 0).bind (·.own dataName) = some (TopLevel.varProperty next) :=
  ⟨(interrupt (a:=.setter) (strict:=true) rfl).1,rfl,rfl⟩

theorem published (a : Action) (writes : a ≠ .duplicate) :
    execute a false = some (.normal (normal a),after a false) ∧
    ((after a false).node 0).bind (·.own target) = some (.fresh nilValue) := by
  cases a <;> first | exact ⟨rfl,rfl⟩ | exact (writes rfl).elim

theorem ordinary_literal (mode : Bool) :
    execute .duplicate mode = some (.normal next,after .duplicate mode) ∧
    ((after .duplicate mode).node 0).bind (·.own target) = none ∧
    ((after .duplicate mode).node 0).bind (·.own dataName) = some (TopLevel.varProperty next) ∧
    (after .duplicate mode).node 5 = some repeated := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Each program retains the exact returned or thrown value and final
heap, including calls, receiver identity, global status and callback count. -/
def OutcomeSeen (a : Action) (strict : Bool) :=
  execute a strict = some (completion a strict,after a strict) ∧
    (after a strict).extra.events = (if a = .direct then [] else [event a]) ∧
    (after a strict).extra.unsupported = false ∧
    (after a strict).node 1 = some a.target ∧
    (a ≠ .direct → Properties.Applied {} acc a.fields a.target) ∧
    (aborts a strict = true →
      (after a strict).node 0 = some a.globals ∧
      Get noAccessor (after a strict) 5 (key "constructor") (.object 5) 2
        (.normal (.object 4),after a strict))

theorem observed (a : Action) (strict : Bool) : OutcomeSeen a strict := by
  obtain ⟨events,supported,installedTarget⟩ := trace a strict
  exact ⟨runs a strict,events,supported,installedTarget,installed a,
    fun bad => (interrupt bad).2.2.2⟩

end JsProof.Test262.DirectiveWrite
