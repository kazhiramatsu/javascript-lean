import FlowClassArrayForwardFrame
import FlowClassSearchBind

/-! The outer name environment is restored without rolling back any
    descriptor write. A captured arguments object keeps its original identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open ArgumentScripts (Frame)
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)

open Flow.Linear (machine)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (allow changed)

def declare (w : Wrapper) : Code Unit :=
  (emit fun h : Realm => h.allocate (CallbackScripts.routine w.activation.params.length)).bind
    fun i => emit fun t => ((),FrameScripts.bindName t w.name (.object i))

theorem declared (w h) : effect (declare w) h = some ((),install h w) := rfl

def publish (m : Frame) (capture : Option String) : Code Unit :=
  .read fun h => .write (restore h m) <|
    match capture with
    | none => .done ()
    | some name => .read fun t => insist (FrameScripts.lookup t name).isSome <|
      .write (FrameScripts.bindName t name (.object m.id)) (.done ())

theorem published (m capture h) : effect (publish m capture) h = (resume h m capture).map receipt := by
  cases capture with
  | none => rfl
  | some name =>
    rw [publish,effect,effect,resume]
    dsimp only
    rw [effect]
    apply allow
    intros
    rfl

def enter (strict : Bool) (w : Wrapper) : Code Frame :=
  (declare w).bind fun _ =>
  (activate strict w.activation).bind fun m =>
  (publish m w.capture).bind fun _ => .done m

def entry (strict : Bool) (w : Wrapper) (h : Realm) : Option (Frame × Realm) := do
  let m ← prepare strict (install h w) w.activation
  return (m,← resume (install h w) m w.capture)

theorem enter_effect (strict w h) : effect (enter strict w) h = entry strict w h := by
  rw [enter,Flow.Linear.sequence,declared,entry]
  apply (activate_reads strict w.activation (install h w)).then_do
  intro m
  apply changed (published m w.capture (install h w))
  intros
  rfl

theorem entry_iff {strict w h m t} :
    Runs machine (enter strict w) h m t ↔
      Prepared strict (install h w) w.activation m ∧ resume (install h w) m w.capture = some t := by
  rw [Flow.Linear.runs_iff,enter_effect,entry,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨x,begin_,rest⟩
    obtain ⟨after,post,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨prepare_iff.mp begin_,post⟩
  · rintro ⟨prep,done⟩
    exact ⟨m,prepare_iff.mpr prep,Assign.bind_some_iff.mpr ⟨_,done,rfl⟩⟩

theorem retained {strict w h m t} (ran : Runs machine (enter strict w) h m t) :
    (install h w).node m.id = none ∧ (∀ i, t.node i = m.heap.node i) ∧
      (strict = true → m.links = []) ∧
      (∀ first, Started strict (install h w) w.activation first →
        ∀ link, link ∉ first.links → link ∉ m.links) := by
  obtain ⟨prep,done⟩ := entry_iff.mp ran
  obtain ⟨_,_,_,_,fresh,_⟩ := prep.origin
  exact ⟨fresh,resume_node done,fun strictMode => (strictMode ▸ prep : Prepared true _ _ _).unmapped,
    fun _ start _ => prep.no_relink start⟩

end JsProof.Test262.ForwardScripts.ForwardFlow
