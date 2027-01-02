import JModelForInCarry
import Test262ForInEvalAction

/-!
Factor an emitted key into assignment, property read, primitive
formatting and accumulator replacement. The read must use the field
in the assigned cell and returns a data value without a getter call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInVisit
open Test262 Test262.ForInEval
open Flow.Linear (Code effect)
open Values (Text)
open AsyncMachine (Ends)

abbrev World := Objects.Heap ForInEval.State

def assign (k : Text) : Code World Unit := .read fun h => .write (bindKey k h) (.done ())

def gather (id : Nat) : Code World (Text × Text) :=
  .read fun h => Flow.Linear.fetch h.extra.index fun field =>
  Flow.Linear.fetch (ForInEval.fetch h id field) fun v =>
  Flow.Linear.fetch (display v) fun word => .done (field,word)

def append (named : Bool) (kv : Text × Text) : Code World ForOf.Exit :=
  .read fun h =>
    let t := update named h kv.1 kv.2
    .write t (.done (.normal (some (.text t.extra.output))))

def action (id : Nat) (named : Bool) : ForInCarry.Actions ForInEval.State := fun k =>
  (assign k).bind fun _ => (gather id).bind (append named)

theorem models (id : Nat) (named : Bool) :
    ForInCarry.Models (action id named) (visit id named) := by
  intro k h
  rw [action,Flow.Linear.sequence,assign,effect,effect,effect]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,gather,effect,Flow.Linear.lookup,visit]
  have pinned : (bindKey k h).extra.index = some k := rfl
  dsimp only
  rw [pinned]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup]
  cases ForInEval.fetch (bindKey k h) id k with
  | none => rfl
  | some v =>
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases display v <;> rfl

theorem reads {id : Nat} {named : Bool} {k : Text} {h t : World} {e : ForOf.Exit}
    (ran : Ends (action id named k) h e t) (ops : Objects.Calls ForInEval.State) :
    ∃ v word, Objects.Get ops (bindKey k h) id (.string k) (.object id) 3
      (.normal v,bindKey k h) ∧ display v = some word ∧ t = update named h k word ∧
        e = .normal (some (.text t.extra.output)) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,models id named k] at ran
  obtain ⟨v,word,hit,fmt,after,exit⟩ := visited ran
  exact ⟨v,word,fetched hit ops,fmt,after,exit⟩

end JsProof.JSCert.Registered.ForInVisit
