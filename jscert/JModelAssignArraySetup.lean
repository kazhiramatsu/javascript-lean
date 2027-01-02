import JModelAssignArrayObserve

/-! Preserve allocation order for a proxy source. Binding layout,
attribute restrictions, and the ordinary setup Set share the live
heap used by the actual Object.assign invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open Test262.ArrayAssignments (Fields ordinary install lock bind Input Statement step Literal)
open Flow.Linear.Gate (allow found value)

def allocate (o : Object) : Code ObjectId :=
  .read fun h =>
    let (i,t) := h.allocate o
    .write t (.done i)

def proxy (ps : Fields) (keys : List Key) : Code Unit :=
  (allocate (ordinary ps)).bind fun target =>
    (allocate {}).bind fun handler =>
      (allocate {}).bind fun method =>
        (allocate {}).bind fun id => .read fun h =>
          .write {h with extra := {h.extra with binding := some ⟨id,target,handler,method,keys⟩}} <|
            .read fun t => .write (bind t "accordionSource" id) (.done ())

theorem proxy_effect (ps keys h) : effect (proxy ps keys) h = some ((),install h ps keys) := rfl

def restrict (k : Key) (writable : Bool) : Code Unit :=
  .read fun h => fetch (named h "target") fun i =>
    .read fun t => fetch (t.node i) fun o =>
      match o.own k with
      | some (.data v w e c) =>
        let d := if writable then Descriptor.data v false e c else .data v w e false
        .write (t.setNode i (o.put k d)) (.done ())
      | _ => .blocked "missing data property"

theorem restrict_effect (k writable h) : effect (restrict k writable) h =
    (lock h k writable).map receipt := by
  rw [restrict,effect,lock]
  apply found
  intro i
  rw [effect]
  apply found
  intro o
  rcases o.own k with _|⟨_|_⟩ <;> rfl

def setup (name : String) (arg : Input) : Code Unit :=
  .read fun h => insist (named h name).isNone <| (input arg).bind fun i => .read fun t =>
    insist (if name = "target" then isArray t i else true)
      (.write (bind t name i) (.done ()))

theorem setup_effect (name arg h) : effect (setup name arg) h =
    (step h (.declare name arg)).map receipt := by
  dsimp only [setup,effect,step,Test262.ArrayAssignments.simple]
  apply allow
  intro _
  apply value (input_effect _ _)
  intro i t
  dsimp only [effect]
  by_cases eq : name = "target"
  · rw [ite_eq_left eq,ite_eq_left eq]
    cases isArray t i <;> rfl
  · rw [ite_eq_right eq,ite_eq_right eq]
    rfl

def setItem (name : String) (k : Key) (x : Literal) : Code Unit :=
  .read fun h => fetch (named h name) fun i =>
    (port (.write i k x.value)).bind fun
      | .normal true => .done ()
      | _ => .blocked "setup write failed"

theorem set_item (name k x h) : effect (setItem name k x) h =
    (step h (.set name k x)).map receipt := by
  dsimp only [setItem,effect,step,Test262.ArrayAssignments.simple]
  apply found
  intro i
  rw [sequence,handles,Objects.Assign.Request.invoke]
  rcases methods.write h i k x.value with _|⟨⟨_|_⟩|_|_,_⟩ <;> rfl

end JsProof.JSCert.Registered.ArrayTransfer
