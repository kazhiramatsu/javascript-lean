import FlowAggregateTargetDispatch
import FlowAggregateFieldsBuild
import Test262AggregateTarget

/-!
Construct a shared newTarget and fresh wrappers from the allocation
cursor. The prototype trap sees the fresh proxy as receiver. A primitive
trap result follows the constructor chain to its realm, while an object
trap result is already the selected prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
open ErrorRender (text noGetters)
open ErrorIdentity (seed Ready Target prototypeKey)
open ErrorBrandComposition (place place_iff)
open ErrorRenderComposition (normal normal_iff)
open AggregateFields (Store Message V ctor empty)
open AggregateTarget (Sites start target sites input custom post newId choose)
open GlobalVisibility (varKey)
variable {h t : Store} {i j : ObjectId} {v : V} {x : Option Nat}
  {vs ws : List V} {n expected : Nat}

open AggregateTarget (World parent getter handlerObject wrapper oneArg)
open FunctionOrigin (Chain)

def parentPlan : Option Nat → Code Store Unit
  | none => .done ()
  | some n => (place false (AggregateTarget.payload n)).bind fun _ => .done ()

theorem parent_trace (x : Option Nat) :
    Trace (parentPlan x) seed () (parent x) := by
  cases x with
  | none => exact done_iff.mpr ⟨rfl,rfl⟩
  | some => exact bind_iff.mpr ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩

def bootstrap (x : Option Nat) : Code Store Unit :=
  (parentPlan x).bind fun _ => .read fun w =>
    (place false (AggregateTarget.targetObject (w.nodes.length + 1))).bind fun ref =>
    (place false (ErrorCause.plain.put ErrorIdentity.constructorKey
      (ErrorCause.hidden (.object ref)))).bind fun _ => .done ()

theorem bootstrapped (x : Option Nat) : Trace (bootstrap x) seed () (start x) := by
  refine then_iff.mpr ⟨_,parent_trace _,?_⟩
  rw [Trace,trace_iff,effect,← trace_iff]
  exact bind_iff.mpr ⟨_,_,place_iff.mpr rfl,bind_iff.mpr
    ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def setup (x : Option Nat) : Code Store (Sites × ObjectId) :=
  (place false getter).bind fun fn =>
  (place false (handlerObject fn)).bind fun receiver =>
  (place false {}).bind fun proxy =>
  (place false empty).bind fun inner =>
  (place false (oneArg inner)).bind fun _ =>
  .done (⟨target x,receiver,fn,proxy⟩,inner)

theorem prepared (x : Option Nat) (h : Store) :
    Trace (setup x) h (sites h x,(wrapper h).nodes.length) (input h) :=
  bind_iff.mpr ⟨_,_,place_iff.mpr rfl,bind_iff.mpr ⟨_,_,place_iff.mpr rfl,
    bind_iff.mpr ⟨_,_,place_iff.mpr rfl,bind_iff.mpr ⟨_,_,place_iff.mpr rfl,
      bind_iff.mpr ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩⟩

def origin : Chain → Code Store FunctionOrigin.RealmId
  | .root _ realm => .done realm
  | .bound _ inner | .proxy _ inner => (origin inner).bind fun realm => .done realm

theorem origin_eq (c : Chain) (w : Store) : effect (origin c) w = some (c.realm,w) := by
  induction c with
  | root => rfl
  | bound _ _ ih | proxy _ _ ih => rw [origin,sequence,ih]; rfl

theorem origin_iff {c : Chain} :
    Trace (origin c) h i t ↔ FunctionOrigin.RealmOf c i ∧ h = t := by
  rw [Trace,trace_iff,origin_eq,Option.some.injEq,Prod.mk.injEq,FunctionOrigin.realm_iff]

def select : V → Code Store ObjectId
  | .object id => .done id
  | .primitive _ | .symbol _ => (origin AggregateTarget.chain).bind fun realm =>
    .done ((if realm = 0 then Target.here else Target.other).proto .aggregate)

theorem select_eq (v : V) (h : Store) :
    effect (select v) h = some (choose v,h) := by
  cases v with
  | object => rfl
  | _ => rw [select,sequence,origin_eq]; rfl

theorem select_iff :
    Trace (select v) h i t ↔ AggregateTarget.Chosen v i ∧ h = t := by
  rw [Trace,trace_iff,select_eq,Option.some.injEq,Prod.mk.injEq,AggregateTarget.choose_iff]

end JsProof.Test262.AggregateTargetComposition
