import JSourceCopyRows

/-! A second way to obtain the list of strings. Inspect the saved
    box in each completed transfer's final heap. Under the original
    verifier this agrees with the parsed source projection, and hence
    with the Get/Put traces. The verifier premise is essential. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

variable {p : TypedSetPrimitive.Program} {tasks : List Task}

def StringCopy.logged (k : Family) (a : Task) : Option Text := do
  let z ← a.run k
  let some (_, .primitive (.text s)) := z.heap.extra.data.boxed | none
  return s

def StringCopy.logs (p : TypedSetPrimitive.Program) := p.tasks.filterMap (StringCopy.logged p.k)

theorem StringCopy.entry (single : k ≠ .all) (ok : a.actual k = some a.expected) :
    StringCopy.logged k a = StringCopy.text a := by
  obtain ⟨z,read,_⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,out⟩ := TypedSetPrimitive.executed single ok
  have did : Runs a.context (ops k a.before.length) TypedSetPrimitive.initial .start z :=
    TypedArrays.Transfer.sound (n:=32) read
  cases did.unique out.machine
  rw [StringCopy.logged,read,Option.bind_eq_bind,Option.bind_some]
  cases answer : a.expected with
  | cells xs =>
    rw [answer] at out
    rw [out.returned.2.2.2.1,StringCopy.text]
    cases a.source with
    | primitive v => cases v <;> rfl
    | object | symbol => rfl
  | typeError =>
    rw [answer] at out
    rw [out.rejected.2.2.2.1,StringCopy.text]
    rcases out.rejected.2.2.1 with eq | eq <;> rw [eq] <;> rfl

theorem StringCopy.batch (single : k ≠ .all)
    (ok : ∀ a ∈ tasks, a.actual k = some a.expected) :
    tasks.filterMap (StringCopy.logged k) = StringCopy.strings tasks := by
  induction tasks with
  | nil => rfl
  | cons a tasks ih =>
    rw [StringCopy.strings,List.filterMap_cons,List.filterMap_cons,
      StringCopy.entry single (ok a (.head _)),ih (fun a mem => ok _ (.tail _ mem))]
    rfl

theorem StringCopy.recorded (ok : TypedSetPrimitive.verify p = true) :
    StringCopy.logs p = StringCopy.strings p.tasks := by
  apply StringCopy.batch (TypedSetPrimitive.verified ok).1
  have all := (Bool.and_eq_true_iff.mp ok).2
  exact fun a mem => of_decide_eq_true ((Values.checked_all _ _).mp all a mem)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.entry
#print axioms JsProof.JSCert.Source.StringCopy.batch
#print axioms JsProof.JSCert.Source.StringCopy.recorded
