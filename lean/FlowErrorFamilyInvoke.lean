import FlowErrorFamilyRealm

/-!
Validate the newTarget before reading its prototype. Allocation extends
the ordinary heap and the separate role map at the same fresh identity.
The slot proves the Error brand independently of visible properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

def fresh (role : Role) (obj : Objects.Object) : Code World ObjectId := .read fun h =>
  let (j,u) := h.heap.allocate obj
  .write {h with heap := u,slots := (j,role)::h.slots} (.done j)

theorem fresh_eq (role : Role) (obj : Objects.Object) (h : World) :
    effect (fresh role obj) h = some (h.fresh role obj) := rfl

def build (p : ObjectId) (msg : Message) : Code World V :=
  (fresh .instanceData (ErrorFamily.errorObject p msg)).bind fun j => .done (.object j)

theorem build_eq (p : ObjectId) (msg : Message) (h : World) :
    effect (build p msg) h = some (h.build p msg) := rfl

theorem branded {p : ObjectId} (ok : Trace (build p m) s v t) :
    ∃ j, v = .object j ∧ s.heap.node j = none ∧
      t.heap.node j = some (ErrorFamily.errorObject p m) ∧ t.role j = .instanceData ∧
      t.objectString j = str "[object Error]" := by
  rw [Trace,trace_iff,build_eq,Option.some.injEq] at ok
  have facts := ErrorFamily.built s p m
  rw [ok] at facts
  exact facts

def target (obj : ObjectId) (construct : Bool) : Code World Family := .read fun h =>
  match h.role obj with
  | .base f => .done f
  | .derived f => insist construct <| fetch (h.heap.node obj) fun o =>
      insist (o.prototype == some f.ctor) (.done f)
  | _ => .blocked "not an Error constructor"

theorem target_eq (obj : ObjectId) (construct : Bool) (h : World) :
    effect (target obj construct) h = (h.target obj construct).map fun a => (a,h) := by
  rw [target,effect,World.target]
  cases h.role obj with
  | derived f =>
    cases construct with
    | false => rfl
    | true =>
      cases h.heap.node obj with
      | none => rfl
      | some o =>
        dsimp only [insist,fetch,ite_true,guard,Bind.bind,Option.bind,Pure.pure]
        cases (o.prototype == some f.ctor) <;> rfl
  | _ => rfl

def invoke (name : String) (construct : Bool) (msg : Message) : Code World V :=
  (findName name).bind fun
    | .object j => (target j construct).bind fun _ =>
        (prototype j).bind fun p => build p msg
    | _ => .blocked "expected a constructor reference"

theorem invoke_eq (name : String) (construct : Bool) (msg : Message) (h : World) :
    effect (invoke name construct msg) h = h.invoke name construct msg := by
  rw [invoke,World.invoke]
  apply feed (findName_eq ..)
  intro value
  cases value with
  | object j =>
    apply feed (target_eq ..)
    intro _
    apply feed (prototype_eq ..)
    intro p
    exact build_eq ..
  | _ => rfl

theorem invoke_iff {construct : Bool} :
    Trace (invoke x construct m) s v t ↔ s.invoke x construct m = some (v,t) := by
  rw [Trace,trace_iff,invoke_eq]

theorem call_new (helper : Helpers) (f : Family) :
    Trace (invoke f.name false m) {helpers := helper} v t ↔
    Trace (invoke f.name true m) {helpers := helper} v t := by
  rw [invoke_iff,invoke_iff,ErrorFamily.call_matches_new helper f m]

end JsProof.Test262.ErrorFamilyComposition
