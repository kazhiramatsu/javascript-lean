import Test262ArrayCopyOrderUpdates

/-!
A successful getter preserves its writes in program order. Reading the
saved binding occurs after those effects. A missing closure or an
unsupported write does not silently provide undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (Call normal Produced range resolved method compare)

def Answer.read (h : Memory) : Answer → Option V
  | .literal d => some (.primitive d)
  | .saved => Indexed.read h global storage

def destination (toLog : Bool) := if toLog then control else source

def Getter.run (env : Table) (h : Memory) : Getter → Option Reply
  | .fail => some (ArrayCopy.raise ArrayCopy.testProto h)
  | .append log d ret => do
    let t ← ArrayCopyOrder.append h (destination log) d
    return (.normal (.primitive ret),t)
  | .write changes ans => do
    let t ← ArrayIncludes.run (ArrayCopyOrder.write env) h changes
    return (.normal (← ans.read t),t)

def enter (env : Table) (id : Nat) (h : Memory) : Option Reply := do
  let code ← select id env
  code.run env h

def calls (env : Table) : Calls State := fun id self args h =>
  if self = .object source ∧ args = [] then
    (enter env id h).getD (ArrayCopy.unknown h)
  else ArrayCopy.unknown h

def Getter.Returned (env : Table) (h : Memory) (v : V) (t : Memory) : Getter → Prop
  | .fail => False
  | .append log d ret => Pushed h (destination log) d t ∧ v = .primitive ret
  | .write changes ans => ArrayIncludes.Sequence (Changed env) h changes t ∧ ans.read t = some v

variable {g : Getter} {h t : Memory} {v : V} {env : Table} {id : Nat}

theorem normal_return (ok : g.run env h = some (.normal v,t)) : g.Returned env h v t := by
  cases g with
  | fail => cases ok
  | append =>
    obtain ⟨_,effect,last⟩ := unpack ok
    cases last
    exact ⟨pushed effect,rfl⟩
  | write =>
    obtain ⟨_,effects,rest⟩ := unpack ok
    obtain ⟨_,answer,last⟩ := unpack rest
    cases last
    exact ⟨(ArrayIncludes.sequence_iff changed_iff).mp effects,answer⟩

theorem entered (ok : calls env id (.object source) [] h = (.normal v,t)) :
    ∃ code, select id env = some code ∧ Getter.Returned env h v t code := by
  rw [calls,ite_eq_left ⟨rfl,rfl⟩] at ok
  cases hit : enter env id h with
  | none => rw [hit] at ok;cases ok
  | some out =>
    rw [hit] at ok
    cases ok
    obtain ⟨_,selected,ran⟩ := unpack hit
    exact ⟨_,selected,normal_return ran⟩

theorem throwing (found : select id env = some .fail) :
    calls env id (.object source) [] h = ArrayCopy.raise ArrayCopy.testProto h := by
  rw [calls,ite_eq_left ⟨rfl,rfl⟩,enter,found]
  rfl

theorem alias_after (writes : ArrayIncludes.run (write env) h changes = some t)
    (saved : Indexed.read t global storage = some v) :
    Getter.run env h (.write changes .saved) = some (.normal v,t) :=
  repack writes (repack saved rfl)
end JsProof.Test262.ArrayCopyOrder
