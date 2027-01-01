import FlowAsyncClassAllTerminal

/-! The accepting VM runs the live reaction scheduler to quiescence.
    Its history records the unprojected jobs. At every cut of the
    verified phase list a resumable machine state also exists. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

variable {p : AsyncClassAll.Program} {last other : Machine} {history more : List Turn}

def program (p : AsyncClassAll.Program) : Code (List Turn) :=
  (start p).bind fun _ => (scheduler p.expected).drain.bind (terminal p)

def Trace (p : AsyncClassAll.Program) (history : List Turn) (last : Machine) : Prop :=
  Flow.VM.Trace (expansion p.expected) (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done history) last)

def Success (p : AsyncClassAll.Program) (last : Machine) : Prop :=
  ∃ history, Trace p history last

theorem Trace.unique (x : Trace p history last) (y : Trace p more other) :
    history = more ∧ last = other :=
  (Flow.VM.execution_iff.mp x).deterministic (Flow.VM.execution_iff.mp y)

theorem trace_iff : Trace p history last ↔
    ∃ first, p.start = some first ∧ Reactions.Runs (engine p.expected) first history last ∧
      history.map phase = p.order ∧ last.complete = true := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,first,init,rest⟩
    obtain ⟨seen,t,drain,final⟩ := Runs.bind_iff.mp rest
    obtain ⟨order,complete,rfl,rfl⟩ := terminal_iff.mp final
    exact ⟨first,(start_exact active_fits).mp init,(installed _).exact.mp drain,order,complete⟩
  · rintro ⟨first,init,run,order,complete⟩
    exact ⟨(),first,(start_exact active_fits).mpr init,
      Runs.bind_iff.mpr ⟨_,_,(installed _).exact.mpr run,
        terminal_iff.mpr ⟨order,complete,rfl,rfl⟩⟩⟩

theorem Trace.cut {pre post : List AsyncClassAll.Phase} (run : Trace p history last)
    (order : p.order = pre ++ post) :
    ∃ first mid, p.start = some first ∧ Segment p.expected first pre mid ∧
      Segment p.expected mid post last := by
  obtain ⟨first,init,drain,labels,_⟩ := trace_iff.mp run
  have parts := segment_iff.mpr (scheduled drain).1
  rw [labels,order] at parts
  obtain ⟨mid,before,after⟩ := append.mp parts
  exact ⟨first,mid,init,before,after⟩

theorem success_iff : Success p last ↔ p.Success last := by
  constructor
  · rintro ⟨history,trace⟩
    obtain ⟨first,init,run,order,done⟩ := trace_iff.mp trace
    obtain ⟨w,made,client⟩ := AsyncElements.bindSome init
    have phases := (scheduled run).1
    rw [order] at phases
    exact ⟨⟨w,first,made,client,phases⟩,done⟩
  · rintro ⟨⟨w,first,made,client,steps⟩,done⟩
    have clean := done
    simp only [Machine.complete,Bool.and_eq_true] at clean
    obtain ⟨history,trace,order⟩ := drained steps (List.isEmpty_iff.mp clean.1.1.1.2)
    exact ⟨history,trace_iff.mpr
      ⟨first,AsyncElementsComposition.following made client,trace,order,done⟩⟩

theorem check_iff : p.check = true ↔ ∃ last, Success p last := by
  rw [p.check_iff]
  exact ⟨fun ⟨t,ok⟩ => ⟨t,success_iff.mpr ok⟩,
    fun ⟨t,ok⟩ => ⟨t,success_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p last, LexedWith AsyncClassAll.lexAll strict effective ts ∧
    AsyncClassAll.parse ts = some p ∧ Success p last

theorem pass_iff {strict : Bool} {raw : String} :
    Pass strict raw ↔ AsyncClassAll.Pass strict raw :=
  ⟨fun ⟨t,q,u,l,r,done⟩ => ⟨t,q,u,l,r,success_iff.mp done⟩,
   fun ⟨t,q,u,l,r,done⟩ => ⟨t,q,u,l,r,success_iff.mpr done⟩⟩

theorem pass {src header body : String} {ts : AsyncClassAll.Input} {p : AsyncClassAll.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncClassAll.lexAll body = .ok ts) (parsed : AsyncClassAll.parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨t,run⟩ := check_iff.mp ok
  exact ⟨ts,p,t,lexedWith _ bind comment tokens strict,parsed,run⟩

theorem Pass.effects {strict : Bool} {raw : String} (ok : Pass strict raw) :
    ∃ ts p history t, LexedWith AsyncClassAll.lexAll strict raw ts ∧
      AsyncClassAll.parse ts = some p ∧ Trace p history t ∧ history.map phase = p.order ∧
      t.active.slots = p.expected.map some ∧ t.active.reported = some true ∧
      t.active.ledger.queue = [] ∧ t.active.ledger.unhandled = [] := by
  obtain ⟨ts,q,t,l,r,history,trace⟩ := ok
  obtain ⟨_,_,_,order,_⟩ := trace_iff.mp trace
  obtain ⟨_,_,_,_,_,post⟩ := AsyncClassAll.Program.Success.post (success_iff.mp ⟨history,trace⟩)
  exact ⟨ts,q,history,t,l,r,trace,order,post⟩

end JsProof.Test262.AsyncClassAllComposition
