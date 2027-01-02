import JModelIteratorThrownLayout
import JModelIteratorLiveBody

/-!
Expand the mapper and each failure site. A getter failure allocates a result object and a getter. An immediate next failure instead allocates the exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open Flow.Linear (onBlocked resume_effect)
open IteratorReplacement (Task invalid)
open IteratorAdapters (instantiate instance_eq')
open FromClient (allocate)
open IteratorShape (ordinaryFunction)
open ArrayCallback (indexValue)

def returning (o : Objects.Object) : Task :=
  (allocate o).bind fun id => .done (.normal (.object id))

theorem returns (o : Objects.Object) (h : Memory) :
    effect (returning o) h = some (IteratorTrace.allocate h o) := rfl

def construct (c : ObjectId) (error : Bool) : Task :=
  onBlocked ((instantiate c (!error)).bind fun id =>
    .done (if error then .throwValue (.object id) else .normal (.object id))) invalid

theorem raise_eq (i : ObjectId) (h : Memory) :
    effect (construct i true) h = some (IteratorInnerThrow.raise h i) := by
  rw [construct,onBlocked,effect,resume_effect,sequence,instance_eq',IteratorInnerThrow.raise]
  rw [show IteratorAdapt.instantiate h i (!true) = IteratorTrace.instanceOf h i from rfl]
  cases IteratorTrace.instanceOf h i with
  | none => rfl
  | some pair => cases pair; rfl

theorem map_eq (i : ObjectId) (h : Memory) :
    effect (construct i false) h = some (IteratorInnerThrow.map h i) := by
  rw [construct,onBlocked,effect,resume_effect,sequence,instance_eq',IteratorInnerThrow.map]
  rw [show (!false) = true from rfl]
  cases IteratorAdapt.instantiate h i true with
  | none => rfl
  | some pair => cases pair; rfl

def outer (n : Nat) : Task :=
  returning {prototype := some root, properties :=
    [(doneKey,.fresh (on false)),(valueKey,.fresh (indexValue n))]}

def inner (i : ObjectId) : Site → Task
  | .advance => construct i true
  | .done => (allocate ordinaryFunction).bind fun fn =>
    returning {prototype := some root,properties := [(doneKey,IteratorLazy.getter fn)]}
  | .value => (allocate ordinaryFunction).bind fun fn =>
    returning {prototype := some root,properties :=
      [(doneKey,.fresh (on false)),(valueKey,IteratorLazy.getter fn)]}

theorem outer_eq (n : Nat) (h : Memory) :
    effect (outer n) h = some (IteratorInnerThrow.outerStep h n) := rfl

theorem inner_eq (i : ObjectId) (site : Site) (h : Memory) :
    effect (inner i site) h = some (IteratorInnerThrow.innerStep h i site) := by
  cases site with
  | advance => exact raise_eq i h
  | done | value => rfl

end JsProof.JSCert.Registered.IteratorThrown
