import JModelAsyncCounter

/-!
Resume an activation once. The body writes the creator's global before
the terminal result is delivered to the newly allocated native promise.
The output keeps both the suspended snapshot and the post-resume state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncCounter
open AsyncMachine Flow.Linear Test262
open GeneratorMeta (World key)
open AsyncConstruct.Foreign (Ready Activation End Tasks fresh globalA increment prepare
  settled pull counter Exact)

def finish : Code Tasks Unit :=
  (Flow.Plan.read fun s : Tasks => .write s.alloc (.done ())).bind fun _ =>
  AsyncMachine.modify fun pending => pending.settle 0 (AsyncGeneratorRequests.ended.result 0)

theorem finish_iff {tasks : Tasks} : Ends finish {} () tasks ↔ settled = some tasks := by
  rw [relation,runs_iff,finish,sequence,effect,effect,effect,pick]
  exact (relation.trans runs_iff).symm.trans modify_iff

def resume (a : Activation) : Code (World × Tasks) Unit :=
  match a.code.work with
  | .empty => .blocked "the generator body does not increment the counter"
  | .increment n =>
    (Cell.left.embed (AsyncMachine.modify fun h => increment h a.code.home n)).bind fun _ =>
      Cell.right.embed finish

theorem resume_iff {s t : World} {a : Activation} {tasks : Tasks} :
    Ends (resume a) (s,{}) () (t,tasks) ↔ pull s a = some (t,tasks) := by
  rw [resume,pull]
  cases a.code.work with
  | empty =>
    constructor
    · intro h; cases relation.mp h
    · intro h; cases h
  | increment n =>
    rw [AsyncMachine.bind]
    constructor
    · rintro ⟨⟨⟩,_,write,next⟩
      obtain ⟨u,change,rfl⟩ := (frame Cell.left).mp write
      obtain ⟨eq,done⟩ := preserved.mp next
      change u = t at eq
      cases eq
      have inc : increment s a.code.home n = some t := modify_iff.mp change
      change (increment s a.code.home n >>= fun u => settled >>= fun ps => some (u,ps)) = _
      rw [inc,pick,finish_iff.mp done,pick]
    · intro h
      obtain ⟨_,write,h⟩ := GeneratorMeta.unpack h
      obtain ⟨_,done,h⟩ := GeneratorMeta.unpack h
      cases h
      exact ⟨(),_,(frame Cell.left).mpr ⟨_,modify_iff.mpr write,rfl⟩,
        preserved.mpr ⟨rfl,finish_iff.mpr done⟩⟩


def session (source : Values.Text) : Code (World × Tasks) Ready :=
  (Cell.left.embed (instantiate source)).bind fun a =>
  .read fun s => (resume a).bind fun _ => .done ⟨a,s.1⟩

theorem session_iff {source : Values.Text} {e : End} :
    Ends (session source) (fresh,{}) e.ready (e.heap,e.tasks) ↔
      AsyncConstruct.Foreign.run source = some e := by
  obtain ⟨⟨a,u⟩,t,ps⟩ := e
  rw [session,AsyncMachine.bind,AsyncConstruct.Foreign.run]
  constructor
  · rintro ⟨b,_,start,pullRun⟩
    obtain ⟨v,before,rfl⟩ := (frame Cell.left).mp start
    obtain ⟨⟨⟩,_,resumeRun,last⟩ := Flow.Runs.bind_iff.mp
      (Flow.Runs.read_iff.mp (relation.mp pullRun))
    change Flow.Runs machine (.done (Ready.mk b v)) _ ⟨a,u⟩ (t,ps) at last
    cases last
    rw [paused.mp before,pick,resume_iff.mp (relation.mpr resumeRun),pick]
    rfl
  · intro h
    obtain ⟨⟨_,_⟩,before,h⟩ := GeneratorMeta.unpack h
    obtain ⟨⟨_,_⟩,after,h⟩ := GeneratorMeta.unpack h
    cases h
    exact ⟨_,_,(frame Cell.left).mpr ⟨_,paused.mpr before,rfl⟩,
      relation.mpr (Flow.Runs.read_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨(),_,relation.mp (resume_iff.mpr after),.done⟩))⟩

theorem observations {source : Values.Text} {e : End} {expected : Nat}
    (success : Ends (session source) (fresh,{}) e.ready (e.heap,e.tasks))
    (post : Exact e expected) :
    Ends (instantiate source) fresh e.ready.active e.ready.paused ∧
    e.ready.paused.data globalA (key "calls") = some (counter 0) ∧
    (∃ n, e.ready.active.code.work = .increment n ∧
      increment e.ready.paused globalA n = some e.heap) ∧
    e.heap.data globalA (key "calls") = some (counter expected) ∧
    e.tasks.lookup 0 = some (.settled (AsyncGeneratorRequests.ended.result 0)) ∧
    e.tasks.queue = [] ∧ e.tasks.unhandled = [] := by
  obtain ⟨start,work,ps⟩ := AsyncConstruct.Foreign.side_effect (session_iff.mp success) post
  exact ⟨paused.mpr start,post.2.1,work,post.2.2.2.2.2.2.2.2,ps⟩

end JsProof.JSCert.Registered.AsyncCounter
