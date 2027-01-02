import JModelModuleStep
import Test262DynamicStreams

/-!
Submit three generator requests in order before running a response.
Each turn uses the actual pending head and the first suspended import.
Once the generator has closed, a further request appends a done result
without issuing another import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamBuffer
open Test262 Test262.DynamicStreams
open Flow (Plan System Runs)
open ModuleStep (Models changeState)

abbrev Buffer := DynamicStreams.Stream
variable {W Q R : Type} {sys : System (Buffer × W) Q R}
  {x : Results} {mode : Producer} {t : Timing} {early : Bool}
  {s u : Buffer} {w z : W}

def submitAt (mode : Producer) (id : Nat) : Plan (Buffer × W) Q R Unit :=
  changeState fun s => submit mode s id

def turn (x : Results) (mode : Producer) (early : Bool) : Plan (Buffer × W) Q R Unit :=
  .read fun (s,w) => match s.phase,s.buffer.pending,s.waiting with
  | .executing,id :: qs,src :: rest =>
    match produce x mode id early src with
    | none => .blocked "unavailable import response"
    | some (result,closed) => .write (settle mode s id qs rest result closed,w) (.done ())
  | _,_,_ => .blocked "no pending item to settle"

theorem submit_iff (mode : Producer) (id : Nat) :
    Models sys (submitAt mode id) (fun s => submit mode s id) := ModuleStep.step

theorem turn_iff (x : Results) (mode : Producer) (early : Bool) :
    Models sys (turn x mode early) (fun s => DynamicStreams.step x mode s early) := by
  intro s u w z
  rw [turn,Runs.read_iff]
  dsimp only
  rw [DynamicStreams.step]
  dsimp only
  have no {msg : String} {r : Option Buffer} (h : r = none) :
      Runs sys (.blocked msg) (s,w) () (u,z) ↔ r = some u ∧ w = z := by
    rw [h]
    exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  cases s.phase <;> try exact no rfl
  dsimp only
  cases s.buffer.pending with
  | nil => exact no rfl
  | cons id qs =>
    dsimp only
    cases s.waiting with
    | nil => exact no rfl
    | cons src rest =>
      dsimp only
      cases produce x mode id early src with
      | none => exact no rfl
      | some result =>
        obtain ⟨value,closed⟩ := result
        dsimp only
        rw [Runs.write_iff,Runs.done_iff]
        exact ⟨fun ⟨_,eq⟩ => by cases eq; exact ⟨rfl,rfl⟩,
          fun ⟨eq,e⟩ => by cases eq; cases e; exact ⟨rfl,rfl⟩⟩

def series (x : Results) (mode : Producer) (t : Timing) : Plan (Buffer × W) Q R Unit :=
  (submitAt mode 0).bind fun _ =>
  (submitAt mode 1).bind fun _ =>
  (submitAt mode 2).bind fun _ =>
  (turn x mode t.first).bind fun _ =>
  (turn x mode t.second).bind fun _ => turn x mode t.last

theorem series_iff : Runs sys (series x mode t) ({},w) () (s,z) ↔
    DynamicStreams.run x mode t = some s ∧ w = z :=
  Models.next (submit_iff mode 0) (Models.next (submit_iff mode 1)
    (Models.next (submit_iff mode 2) (Models.next (turn_iff x mode t.first)
      (Models.next (turn_iff x mode t.second) (turn_iff x mode t.last)))))

theorem drained (ran : Runs sys (series x mode t) ({},w) () (s,z)) :
    s = DynamicStreams.complete x mode ∧ s.buffer.Ordered ∧ s.buffer.pending = [] ∧
      s.buffer.delivered.map Prod.fst = [0,1,2] ∧ w = z := by
  obtain ⟨done,same⟩ := series_iff.mp ran
  obtain ⟨result,fifo,empty,ids⟩ := finished x mode t
  cases Option.some.inj (done.symm.trans result)
  exact ⟨rfl,fifo,empty,ids,same⟩

theorem next_done (ran : Runs sys (series x mode t) ({},w) () (s,z)) (id : Nat) :
    ∃ u, Runs sys (submitAt mode id) (s,z) () (u,z) ∧ u.sent = elements ∧
      u.buffer.pending = [] ∧
      u.buffer.delivered = s.buffer.delivered ++ [(id,AsyncGeneratorRequests.ended)] := by
  rw [(drained ran).1]
  obtain ⟨u,submitted,rest⟩ := after_completion x mode id
  exact ⟨u,(submit_iff _ _).mpr ⟨submitted,rfl⟩,rest⟩

end JsProof.JSCert.Registered.StreamBuffer
