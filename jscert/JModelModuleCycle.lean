import JModelModuleCycleRun

/-!
The caller and the throwing dependency contribute independent strings.
A successful observation forces them to agree. With the resulting
nonempty cycle root both editions share the entire final report,
including the original thrown object and the empty rejection queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleFile
open Test262 Test262.DynamicCycle
open Flow (Runs System)
open Modules (File)
open CycleRun (Session)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {caller : File} {fs : Files} {msg : Values.Text} {p : DynamicCycle.Program} {r : Report}

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (caller : File) (fs : Files)
    (p : DynamicCycle.Program) (msg : Values.Text) (r : Report) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) parse caller.source) s p s ∧
    Modules.Parse.ascii p.first.path = some fs.entry.name ∧
    Modules.Parse.ascii p.next.path = some fs.c.name ∧
    CycleRead.Graph sys s caller fs msg ∧ Session .es2025 p msg r

theorem agreement (h : Evidence sys s strict caller fs p msg r) :
    msg = p.expected ∧ (∀ e, Session e p msg r) ∧ r.first = .object 11 ∧
    r.later = r.first ∧ r.state.started = [.a,.c,.b] ∧
    r.state.tasks.lookup 0 = some (.settled (DynamicCycle.rejected 11)) ∧
    r.state.tasks.lookup 8 = some (.settled (DynamicCycle.rejected 11)) ∧
    r.state.tasks.queue = [] ∧ r.state.tasks.unhandled = [] ∧
    r.notices = [[]] ∧ r.listener.queue = [] ∧ r.listener.unhandled = [] := by
  have ran := h.2.2.2.2
  have got := CycleRun.observation ran
  refine ⟨CycleRun.message ran,CycleRun.editions ran,got.caughtMain,got.caughtC,?_⟩
  rw [got.final]
  have again := got.reentry
  exact ⟨again.noReplay,again.first,again.last,again.finished.1,again.finished.2,got.notification⟩

theorem cached (h : Evidence sys s strict caller fs p msg r) (e : Edition)
    {v : Vertex} (root : (r.state.cell v).root = some .b) :
    Runs Flow.Linear.machine (CycleRoot.resume e v) r.state 9 r.state := by
  have got := CycleRun.observation (CycleRun.editions h.2.2.2.2 e)
  rw [got.final] at root ⊢
  exact CycleRoot.resume_iff.mpr (got.reentry.cache v root)

theorem evidence_iff :
    (∃ msg r, Evidence sys s strict caller fs p msg r) ↔ Completed strict caller fs p := by
  constructor
  · rintro ⟨text,r,read,entry,retry,graph,ran⟩
    have same := CycleRun.message ran
    subst text
    refine ⟨CycleRead.parsed_iff.mp read,entry,retry,CycleRead.graph_iff.mp graph,?_⟩
    intro e
    have also := CycleRun.editions ran e
    exact ⟨r,CycleRun.session_iff.mp also,CycleRun.observation also⟩
  · intro h
    obtain ⟨r,run,_⟩ := h.execution .es2025
    exact ⟨p.expected,r,CycleRead.parsed_iff.mpr h.reads,h.entry,h.retry,
      CycleRead.graph_iff.mpr h.graph,CycleRun.session_iff.mpr run⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ caller fs p msg r, files = [caller,fs.entry,fs.b,fs.c,fs.a,fs.x] ∧
      Evidence sys s strict caller fs p msg r

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicCycle.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨caller,fs,p,eq,h⟩
    obtain ⟨msg,r,proof⟩ := (evidence_iff (sys := sys) (s := s)).mpr h
    exact ⟨_,_,_,msg,r,eq,proof⟩
  · rintro ⟨caller,fs,p,msg,r,eq,h⟩
    exact ⟨_,_,_,eq,evidence_iff.mp ⟨msg,r,h⟩⟩

end JsProof.JSCert.Registered.CycleFile
