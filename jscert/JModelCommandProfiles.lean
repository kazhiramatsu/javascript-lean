import JModelCommandFile

/-!
Two ways to start a statement block. A reader can guarantee an
observation and the script can start in a fixed empty heap. A setup
phase may instead construct a heap whose invariant must survive the run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Commands
open Test262
variable {T P H L : Type} {step : H → L → Option H}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {init : P → Option H} {items : P → List L} {accept : P → Prop}
  {rel : H → List L → H → Prop} {src : String} {mode : Bool}
  {s t : H} {xs : List L}

theorem fresh_file {empty : H}
    (seen : ∀ {ts p}, parser ts = some p → accept p)
    (corresponds : ∀ {h ls z}, rel h ls z ↔ Trace step h ls z) :
    (∃ ts p z, LexedWith lexer mode src ts ∧ parser ts = some p ∧ rel empty (items p) z) ↔
    File lexer parser (fun _ => some empty) items step accept mode src := by
  rw [file_iff]
  constructor
  · rintro ⟨ts,p,z,read,parsed,done⟩
    exact ⟨ts,p,read,parsed,seen parsed,empty,z,rfl,corresponds.mp done⟩
  · rintro ⟨ts,p,read,parsed,_,w,z,seed,path⟩
    cases seed
    exact ⟨ts,p,z,read,parsed,corresponds.mpr path⟩

theorem preserves {A : Type} {view : H → A}
    (frame : ∀ {h x z}, step h x = some z → view z = view h)
    (trace : Trace step s xs t) : view t = view s := by
  have impl : Implements step (fun h l z => step h l = some z) := Iff.rfl
  induction xs generalizing s with
  | nil =>
    cases Series.empty.mp ((trace_iff impl).mp trace)
    rfl
  | cons x rest ih =>
    obtain ⟨u,hit,tail⟩ := Series.cons.mp ((trace_iff impl).mp trace)
    exact (ih ((trace_iff impl).mpr tail)).trans (frame hit)

/-- No extra acceptance predicate is needed after a successful setup.
Return the original program and observe the invariant of that very trace. -/
def SetupFile (lexer : String → JsProof.Result T) (parser : T → Option P)
    (init : P → Option H) (items : P → List L) (step : H → L → Option H)
    {A : Type} (view : H → A) (mode : Bool) (src : String) : Prop :=
  ∃ header body p h z, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
    init p = some h ∧ view z = view h ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start
      (load lexer parser init items step body Flow.Plan.done) h) (Flow.VM.start (.done p) z)

theorem setup_file {A : Type} {view : H → A}
    (frame : ∀ {h x z}, step h x = some z → view z = view h)
    (corresponds : ∀ {h ls z}, rel h ls z ↔ Trace step h ls z) :
    (∃ ts p z, LexedWith lexer mode src ts ∧ parser ts = some p ∧
      ∃ h, init p = some h ∧ rel h (items p) z) ↔
    SetupFile lexer parser init items step view mode src := by
  constructor
  · rintro ⟨ts,p,z,⟨head,body,eq,valid,read⟩,parsed,h,start,done⟩
    have tr := corresponds.mp done
    exact ⟨head,body,p,h,z,eq,(headerOK_eq head).symm.trans valid,start,preserves frame tr,
      load_iff.mpr ⟨ts,p,h,z,read,parsed,start,tr,Flow.VM.execution_iff.mpr .done⟩⟩
  · rintro ⟨head,body,p,h,z,eq,valid,_,_,path⟩
    obtain ⟨ts,q,u,v,read,parsed,start,whole,_⟩ := load_iff.mp path
    exact ⟨ts,q,v,⟨head,body,eq,(headerOK_eq head).trans valid,read⟩,parsed,
      u,start,corresponds.mpr whole⟩

end JsProof.JSCert.Registered.Commands
