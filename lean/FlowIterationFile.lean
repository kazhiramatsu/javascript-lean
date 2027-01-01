import FlowIterationObserver

/-! One shared event loop and handler stack for for-await bindings.
The effect theorem recovers the ordered transfer, binding, asynchronous
cleanup and observer states of the original script proof. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IterationComposition
open AsyncForBinding (World Job Exit)
open Destructuring (State)
open Flow (Runs Component)

def scheduler (p : AsyncForBinding.Program) (h : Bool) :
    QueueComposition.Scheduler World Job Requests Replies where
  signal := .inr ()
  pack := .inr
  unpack := fun
    | .inr seen => some seen
    | .inl _ => none
  reply := fun _ => rfl
  handle := fun job => .read fun s => handle p h s job

def expansion (p : AsyncForBinding.Program) (h : Bool) :
    Flow.Expansion World Requests Replies
  | .inl q => data.lift data.pack (BindingComposition.expansion q)
  | .inr () => (scheduler p h).dispatch (AsyncForBinding.engine p h)

def machine (p : AsyncForBinding.Program) (h : Bool) := Flow.plain (expansion p h)

variable {p : AsyncForBinding.Program} {h strict : Bool} {s t : World} {jobs : List Job}

theorem component (p : AsyncForBinding.Program) (h : Bool) :
    data.Fits BindingComposition.machine (machine p h) := ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem installed (p : AsyncForBinding.Program) (h : Bool) :
    (scheduler p h).Fits (AsyncForBinding.engine p h) (machine p h) := by
  refine ⟨fun _ => trivial,rfl,?_⟩
  intro j s t
  exact Runs.read_iff.trans (handle_exact (component p h) p h s j)

def Executes (p : AsyncForBinding.Program) (h : Bool)
    (s : World) (jobs : List Job) (t : World) : Prop :=
  Starts p s ∧ Flow.VM.Trace (expansion p h) (Flow.VM.start (scheduler p h).drain s)
    (Flow.VM.start (.done jobs) t)

theorem executes_iff :
    Executes p h s jobs t ↔
      AsyncForBinding.launch p = some s ∧ Reactions.Runs (AsyncForBinding.engine p h) s jobs t :=
  and_congr starts_iff ((installed p h).equivalent.trans QueueComposition.executes_iff)

theorem run_iff (n : Nat) :
    p.run h n = some t ↔ ∃ s js, Executes p h s js t ∧ js.length ≤ n := by
  constructor
  · intro run
    obtain ⟨first,log,beginning,steps,len⟩ := AsyncForBinding.Program.sound run
    exact ⟨_,_,executes_iff.mpr ⟨beginning,steps⟩,len⟩
  · rintro ⟨first,log,trace,len⟩
    obtain ⟨beginning,steps⟩ := executes_iff.mp trace
    rw [AsyncForBinding.Program.run,beginning]
    exact QueueComposition.bounded.mpr ⟨_,QueueComposition.executes_iff.mpr steps,len⟩

theorem execution_iff :
    Executes p h s jobs t ∧ AsyncForBinding.Accepted p t ↔
      AsyncForBinding.Execution p h s jobs t := by
  rw [executes_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun ok => ⟨⟨ok.start,ok.steps⟩,ok.accepted⟩⟩

theorem effects (ran : Executes p h s jobs t) (accepted : AsyncForBinding.Accepted p t) :
    ∃ r d final, AsyncForBinding.Post p h s jobs t r d final :=
  (execution_iff.mp ⟨ran,accepted⟩).effects

def Pass (h strict : Bool) (src : String) : Prop :=
  ∃ ts p start jobs final, LexedWith AsyncForBinding.lexAll strict src ts ∧
    AsyncForBinding.parse ts = some p ∧ Executes p h start jobs final ∧
    AsyncForBinding.Accepted p final

theorem pass_iff {src : String} :
    Pass h strict src ↔ AsyncForBinding.Pass h strict src := by
  constructor
  · rintro ⟨ts,p,s,js,t,lex,parse,ran,ok⟩
    exact ⟨ts,p,lex,parse,s,js,t,execution_iff.mp ⟨ran,ok⟩⟩
  · rintro ⟨ts,p,lex,parse,s,js,t,exec⟩
    exact ⟨ts,p,s,js,t,lex,parse,execution_iff.mpr exec⟩

end JsProof.Test262.IterationComposition
