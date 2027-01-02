import FlowErrorAbruptMessage

/-!
Evaluate the supplied argument before the constructor or borrowed method.
The accessor case allocates a getter and receiver separately, then calls
the getter with that receiver in an ordinary property lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorTextComposition (Operation)

def argument : Bad → Code Store V
  | .symbol => .read fun w => .done (.symbol (w.nodes.length + 1))
  | .blocked rev => (fresh (ErrorAbrupt.blocked rev)).bind fun j => .done (.object j)

theorem argument_eq (bad : Bad) (w : Store) :
    effect (argument bad) w = some (bad.argument w) := by
  cases bad <;> rfl

def site (value : V) : Site → Operation Unit V
  | .constructor f => constructor f value
  | .render => (fresh (ErrorAbrupt.generic value)).bind fun obj =>
      ErrorTextComposition.invoke (ops quiet) quiet (.object obj)

theorem site_eq (value : V) (point : Site) (w : Store) :
    effect (site value point) w = point.run w value := by
  cases point with
  | constructor => exact constructor_eq ..
  | render =>
    rw [site,sequence,fresh,effect,effect,effect]
    exact ErrorTextComposition.invoke_eq ..

def showField (f : Field) : Operation Unit V :=
  (fresh {}).bind fun g => (fresh (f.ownObject g)).bind fun j =>
    let call := ErrorAbrupt.getter g j []
    ErrorTextComposition.invoke (ops call) call (.object j)

theorem show_eq (f : Field) (w : Store) :
    effect (showField f) w = f.show w := by
  rw [showField,sequence,fresh,effect,effect,effect]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,fresh,effect,effect,effect]
  exact ErrorTextComposition.invoke_eq ..

def request : Request → Operation Unit V
  | .convert point bad => (argument bad).bind fun x => site x point
  | .getter field => showField field

theorem request_eq (r : Request) (w : Store) :
    effect (request r) w = r.run w := by
  cases r with
  | convert =>
    rw [request,sequence,argument_eq]
    exact site_eq ..
  | getter => exact show_eq ..

theorem request_iff : Trace (request req) h status t ↔ req.run h = some (status,t) := by
  rw [Trace,trace_iff,request_eq]

theorem failed_at {point : Site} {bad : Bad} (ready : ErrorAbrupt.Realm h) :
    let (value,w) := bad.argument h
    let j := w.nodes.length
    let u := (w.allocate (point.receiver value)).2
    Trace (request (.convert point bad)) h .typeError u ∧ ErrorAbrupt.Realm u ∧
      w.node j = none ∧ u.node j = some (point.receiver value) := by
  obtain ⟨error,world,freshAt,receiver⟩ := ErrorAbrupt.failAt ready point bad
  exact ⟨request_iff.mpr error,world,freshAt,receiver⟩

end JsProof.Test262.ErrorAbruptComposition
