import JModelArraySetterOrdinary

/-! Install getter and setter as separate allocations. A callback-local
method is a different allocation with all data flags disabled. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

abbrev Step := Flow.Linear.Code SetterScripts.Machine Unit

def install (p : SetterScripts.Pair) : Step :=
  .read fun m =>
  insist (p.formal != p.target) <|
  fetch (SearchEffects.lookup m.heap p.object) fun
  | .object i => fetch (m.heap.node i) fun o =>
    insist (o.extensible && (o.own p.key).isNone) <|
    fetch (SearchEffects.updated o p.key (p.descriptor m.heap)
      (ArrayScripts.isArray (SearchEffects.project m.heap) i)) fun after =>
    .write {m with heap := (p.getter m.heap).2} <|
    .read fun n =>
      let allocated := n.heap.allocate (CallbackScripts.routine 1)
      .write {n with heap := allocated.2} <|
      .read fun u =>
        .write ⟨u.heap.setNode i after,(allocated.1,p.target)::u.entries⟩ (.done ())
  | _ => .blocked "setter holder is not an object"

theorem install_effect (p m) : effect (install p) m = (p.install m).map receipt := by
  rw [install,effect,SetterScripts.Pair.install]
  apply allow
  intro _
  apply found
  intro x
  cases x with
  | object i =>
    apply found
    intro o
    apply allow
    intro _
    apply found
    intro after
    rfl
  | _ => rfl

theorem pair_iff {p} : Runs machine (install p) m () z ↔ p.install m = some z := by
  rw [runs_iff,install_effect]
  cases p.install m <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem pair {p} (run : Runs machine (install p) m () z) :
    ∃ i o after, SearchEffects.lookup m.heap p.object = some (.object i) ∧
      m.heap.node i = some o ∧ o.own p.key = none ∧
      z.heap.node i = some after ∧ after.own p.key = some (p.descriptor m.heap) ∧
      SetterScripts.resolve (p.setter m.heap).1 z.entries = some p.target ∧
      (p.getter m.heap).1 ≠ (p.setter m.heap).1 :=
  SetterScripts.Pair.placed (pair_iff.mp run)

def method (p : SetterScripts.Method) : Code Unit :=
  .read fun h =>
  fetch (SearchEffects.lookup h p.object) fun
  | .object id => fetch (h.node id) fun o =>
      insist (SearchEffects.ordinary h id && o.extensible && (o.own p.kind.key).isNone) <|
      (SearchEffects.HookFlow.close (.simple p.body)).bind fun fn =>
        .read fun t => .write (t.setNode id (o.put p.kind.key
          (.data (.object fn) false false false))) (.done ())
  | _ => .blocked "method holder is not an object"

theorem method_effect (p h) : effect (method p) h = (p.install h).map receipt := by
  rw [method,effect,SetterScripts.Method.install]
  apply found
  intro x
  cases x with
  | object id =>
    apply found
    intro o
    apply allow
    intro _
    rfl
  | _ => rfl

def expose (target : String) (k : Key) (b : Intrinsic) : Code Unit :=
  .read fun h =>
  fetch (SearchEffects.lookup h target) fun
  | .object id => fetch (SearchEffects.lookup h b.name) (SearchEffects.HookFlow.update id k)
  | _ => .blocked "intrinsic target is not an object"

theorem expose_effect (target k b h) : effect (expose target k b) h =
    (SetterScripts.expose h target k b).map receipt := by
  rw [expose,effect,SetterScripts.expose]
  apply found
  intro x
  cases x with
  | object id =>
    apply found
    exact fun v => SearchEffects.HookFlow.update_effect id k v h
  | _ => rfl

end JsProof.JSCert.Registered.ArraySetterVM
