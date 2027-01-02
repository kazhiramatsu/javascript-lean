import FlowLinearFetch
import JModelIteratorClassFieldAllocate
import JModelIteratorAdapterConvert

/-!
Use the same ordinary and derived class allocation plans for identity comparisons and live-method wrappers. The ordinary constructor reads the actual prototype before allocating the instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorAdapt (ClassSpec Source Bad Contrast Test)
open IteratorPlan (iterProto iterCtor hidden)
open IteratorShape (fromId ordinaryFunction functionProto)
open IteratorStream (iteratorKey listProto)
open Iteration.From (Handle)
open IteratorFrom (initial cfg)
open IteratorObserved (Field)
variable {fixed yes derived : Bool} {spec : ClassSpec} {src : Source} {mark : Test}
  {j c : ObjectId} {v : V} {w : Handle} {exit : Objects.Completion Handle} {q : Contrast}
open FromClient (makeClass class_eq derive derive_eq allocate)
open IteratorClassFields (instanceAt instance_eq)
open Keyed.Constructor (nextKey)

def defineClass (derived : Bool) : Code Memory ObjectId :=
  if derived then derive else makeClass ⟨functionProto,some root⟩

theorem define_eq (derived : Bool) (h : Memory) :
    effect (defineClass derived) h = IteratorAdapt.defineClass h derived := by
  cases derived with
  | false => exact class_eq ⟨functionProto,some root⟩ h
  | true => exact derive_eq h

theorem define_iff :
    Ends (defineClass derived) h c t ↔ IteratorAdapt.defineClass h derived = some (c,t) := by
  rw [relation,Flow.Linear.runs_iff,define_eq]

def prototype (c : ObjectId) : Code Memory ObjectId :=
  .read fun h => fetch (IteratorShape.readPrototype h c) .done

theorem prototype_iff :
    Ends (prototype c) h i h ↔ IteratorShape.readPrototype h c = some i := by
  rw [prototype,relation,Flow.Runs.read_iff,Flow.Linear.fetch_done,and_iff_left rfl]

def instantiate (c : ObjectId) (derived : Bool) : Code Memory ObjectId :=
  if derived then instanceAt c
  else (prototype c).bind fun i => allocate {prototype := some i}

theorem instance_eq' (c : ObjectId) (derived : Bool) (h : Memory) :
    effect (instantiate c derived) h = IteratorAdapt.instantiate h c derived := by
  cases derived with
  | true => exact instance_eq c h
  | false =>
    change effect ((prototype c).bind _) h = IteratorTrace.instanceOf h c
    rw [sequence,prototype,effect,Flow.Linear.lookup,IteratorShape.readPrototype,IteratorTrace.instanceOf]
    cases staticRead h c (key "prototype") with
    | none => rfl
    | some tag => cases tag <;> rfl

theorem instance_iff :
    Ends (instantiate c derived) h i t ↔ IteratorAdapt.instantiate h c derived = some (i,t) := by
  rw [relation,Flow.Linear.runs_iff,instance_eq']

theorem fresh (ran : Ends (instantiate c derived) h i t) :
    ∃ p, (∀ op : Calls Cell, IteratorApply.Read op h c (key "prototype") (.object p)) ∧
      h.node i = none ∧ t.node i = some {prototype := some p} := by
  obtain ⟨p,read,missing,made⟩ := IteratorAdapt.instantiated (instance_iff.mp ran)
  exact ⟨p,fun call => IteratorApply.read_iff.mpr (read call),missing,made⟩

def install (p : ObjectId) (proto : Objects.Object) (identity : Bool) : Code Memory (Option ObjectId) :=
  let add := if identity then (allocate ordinaryFunction).bind fun i => .done (some i)
             else (.done none : Code Memory (Option ObjectId))
  add.bind fun id =>
    let methods := match id with
      | some i => proto.put iteratorKey (hidden i)
      | none => proto
    (allocate ordinaryFunction).bind fun n => .read fun h =>
      .write (h.setNode p (methods.put nextKey (hidden n))) (.done id)

theorem install_iff {o : Objects.Object} {identity : Bool} {id : Option ObjectId} :
    Ends (install i o identity) h id t ↔ IteratorAdapt.install h i o identity = (t,id) := by
  rw [relation,Flow.Linear.runs_iff]
  cases identity <;>
    exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩

end JsProof.JSCert.Registered.IteratorAdapters
