import JModelRealmTarget

/-!
For Reflect.construct, resolve the invoked constructor independently
from newTarget. Only newTarget supplies the prototype value and realm.
Bind the result before resolving the identity expected by the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RealmConstructor
open Test262 Test262.ProtoRealm
open GeneratorMeta (V key)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch require require_iff)
variable {s t u : ProtoRealm.World} {actor : Actor} {p : ProtoRealm.Plan}
  {x : String} {c : ProtoRealm.Command} {cs xs ys : List ProtoRealm.Command}
  {es fs gs : List ProtoRealm.Event}

variable {op : ProtoRealm.Operation} {dest : Destination} {ctor observed : String}
  {expected : ProtoRealm.Expected} {result : Product}

def inputs : ProtoRealm.Operation → Code ProtoRealm.World ProtoRealm.Plan
  | .reflect name args => .read fun h =>
    fetch (h.callee name) fun f => fetch (h.inputs args) fun vals => fetch (prepare f vals) .done
  | .fromEmpty => .done .fromEmpty
  | .ofThree i j k => .done (.ofThree i j k)

theorem inputs_iff :
    Runs machine (inputs op) s p t ↔ s.plan op = some p ∧ s = t := by
  cases op with
  | reflect name args =>
    rw [inputs,Runs.read_iff,World.plan]
    cases s.callee name with
    | none => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
    | some f =>
      rw [fetch]
      cases s.inputs args with
      | none => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
      | some vals =>
        rw [fetch,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_bind,Option.bind_some]
        cases prepare f vals with
        | none => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
        | some prepared =>
          rw [fetch,Runs.done_iff]
          exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩
  | fromEmpty | ofThree =>
    rw [inputs,Runs.done_iff,World.plan]
    exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩

def create (actor : Actor) (p : ProtoRealm.Plan) : Code ProtoRealm.World Product :=
  (select actor p.fallback).bind fun parent => .read fun h => .done ⟨h.next,p,parent⟩

theorem create_iff :
    Runs machine (create actor p) s result t ↔ Constructed actor s.next p result ∧ s = t := by
  rw [create,select_eq,Flow.Plan.bind,Runs.read_iff,Runs.done_iff,← plain_iff]
  rfl

def compare (dest : Destination) (x : String) (op : ProtoRealm.Operation) (ctor observed : String)
    (expected : ProtoRealm.Expected) : Code ProtoRealm.World (List ProtoRealm.Event) :=
  .read fun h => fetch (h.newTarget ctor) fun a =>
    (inputs op).bind fun prepared => (create a prepared).bind fun product =>
    .read fun active => fetch (active.bind dest x product) fun after =>
    .write after <| require (x = observed) <|
    .read fun now => fetch (now.expected expected) fun parent =>
    require (product.parent = parent) (.done [⟨ctor,x,a,product⟩])

theorem compare_iff :
    Runs machine (compare dest x op ctor observed expected) s es t ↔
      Step s (.compare dest x op ctor observed expected) (es,t) := by
  rw [compare,Runs.read_iff]
  constructor
  · intro ran
    cases active : s.newTarget ctor with
    | none => rw [active] at ran; cases ran
    | some a =>
      rw [active,fetch,Runs.bind_iff] at ran
      obtain ⟨plan,_,input,more⟩ := ran
      obtain ⟨ready,rfl⟩ := inputs_iff.mp input
      obtain ⟨product,_,made,rest⟩ := Runs.bind_iff.mp more
      obtain ⟨created,rfl⟩ := create_iff.mp made
      rw [Runs.read_iff] at rest
      cases saved : s.bind dest x product with
      | none => rw [saved] at rest; cases rest
      | some h =>
        rw [saved,fetch,Runs.write_iff,require_iff] at rest
        obtain ⟨rfl,endStep⟩ := rest
        rw [Runs.read_iff] at endStep
        cases want : h.expected expected with
        | none => rw [want] at endStep; cases endStep
        | some v =>
          rw [want,fetch,require_iff,Runs.done_iff] at endStep
          obtain ⟨rfl,rfl,rfl⟩ := endStep
          exact .compare active ready created saved (bound saved).1 want
  · intro step
    cases step with
    | compare active ready made saved _ want =>
      rw [active,fetch,Runs.bind_iff]
      refine ⟨_,_,inputs_iff.mpr ⟨ready,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,create_iff.mpr ⟨made,rfl⟩,?_⟩⟩
      rw [Runs.read_iff,saved,fetch,Runs.write_iff,require_iff,Runs.read_iff,want,fetch,require_iff]
      exact ⟨rfl,rfl,.done⟩

end JsProof.JSCert.Registered.RealmConstructor
