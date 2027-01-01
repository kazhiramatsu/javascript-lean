import FlowPromiseBarrierDeliver
import Test262PromiseBarrierLaws

/-!
Record a cell change before re-entering the user callback. A duplicate
call still leaves an invocation and a change on the two logs. It does
not reach the handler and its result is always undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBarrierComposition
open PromiseBarrier
open Flow.Linear (effect machine expansion fetch insist store store_then store_bind store_iff)

def advance (c : Change) : Code Signal :=
  .read fun w => fetch (w.progress.now.next c) fun next =>
    .write {w with progress := w.progress.record c next.1 next.2} (.done next.2)

theorem advance_eq (c : Change) (w : World) :
    effect (advance c) w =
      (w.progress.advance c).map (fun r => (r.2,{w with progress := r.1})) := by
  rw [advance,effect,Tape.advance]
  cases w.progress.now.next c with
  | none => rfl
  | some p => cases p; rfl

theorem advance_iff {c : Change} {w t : World} {sig : Signal} :
    Flow.Runs machine (advance c) w sig t ↔
      Step w.progress.now c t.progress.now sig ∧
        t = {w with progress := w.progress.record c t.progress.now sig} := by
  rw [Flow.Linear.runs_iff,advance_eq]
  constructor
  · intro h
    cases e : w.progress.advance c with
    | none => rw [e] at h; cases h
    | some r =>
      obtain ⟨p,v⟩ := r
      rw [e] at h
      cases Option.some.inj h
      obtain ⟨step,log⟩ := Tape.advance_iff.mp e
      exact ⟨step,congrArg (fun tape => {w with progress := tape}) log⟩
  · rintro ⟨step,eq⟩
    have next : w.progress.advance c = some (w.progress.record c t.progress.now sig,sig) :=
      Tape.advance_iff.mpr ⟨step,rfl⟩
    rw [next]
    exact congrArg (fun u => some (sig,u)) eq.symm

def trigger (f : File) (c : Change) : Code Reply :=
  (advance c).bind fun sig => (dispatch f c sig).bind fun _ => .done (f.reply c sig)

theorem trigger_eq (f : File) (c : Change) (w : World) :
    effect (trigger f c) w = (w.trigger f c).map Prod.swap := by
  rw [trigger,Flow.Linear.sequence,advance_eq,World.trigger]
  cases w.progress.advance c with
  | none => rfl
  | some r =>
    obtain ⟨p,sig⟩ := r
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,dispatch_eq]
    cases World.onSignal {w with progress := p} f c sig <;> rfl

def invoke (f : File) (fn : Callback) (v : Atom) : Code Reply :=
  .read fun w => .write (w.log (.invoke fn v)) <|
    match fn with
    | .element i r => trigger f (.set i ⟨r,v⟩)
    | .direct r => (deliver f ⟨.direct,r,.direct v⟩).bind fun _ => .done .undef

theorem invoke_eq (f : File) (fn : Callback) (v : Atom) (w : World) :
    effect (invoke f fn v) w = (w.invoke f fn v).map Prod.swap := by
  cases fn with
  | element i r => exact trigger_eq f _ (w.log (.invoke (.element i r) v))
  | direct r =>
    rw [invoke,effect,effect,Flow.Linear.resume,deliver_eq,World.invoke]
    dsimp only
    cases (w.log (.invoke (.direct r) v)).deliver f ⟨.direct,r,.direct v⟩ <;> rfl

theorem duplicate {w : World} {i : Nat} {old : Answer}
    (prior : slot w.progress.now.slots i = some (some old))
    (f : File) (r : Bool) (v : Atom) :
    let logged := w.log (.invoke (.element i r) v)
    let tape := w.progress.record (.set i ⟨r,v⟩) w.progress.now .duplicate
    Flow.VM.Trace expansion (Flow.VM.start (invoke f (.element i r) v) w)
      (Flow.VM.start (.done .undef) {logged with progress := tape}) := by
  rw [Flow.Linear.trace_iff,invoke_eq,duplicate_call prior]
  rfl

end JsProof.Test262.PromiseBarrierComposition
