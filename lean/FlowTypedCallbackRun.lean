import FlowTypedCallbackCheck

/-! A single request machine ties the whole loop to the observations
of exactly its own result. Recover byte reads and receiver binding from
that trace instead of checking these as unrelated premises. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open Flow.Callback.Typed (walk Trace)
variable {p : TypedCallback.Program} {mode little half : Bool} {c : Call} {k : Element}
  {f : Factory} {mem : Objects.DataViews.Bytes} {out : Trail Log}
  {dest : TypedCallback.Target}

def dispatch (p : TypedCallback.Program) (mode : Bool) (c : Call)
    (k : Element) (f : Factory) (le : Bool) (mem : Objects.DataViews.Bytes) :
    Action (Objects.Completion V × TypedCallback.Target) :=
  let q := machine p mode c
  (walk c (read p k f le mem) q q.loop.begin 0 q.length).bind fun status =>
    .read fun s =>
      (conclude p mode c ⟨status,s.heap,s.log.reverse⟩).bind fun d => .done (status,d)

def Checked (p : TypedCallback.Program) (mode : Bool) (c : Call)
    (k : Element) (f : Factory) (le : Bool) (mem : Objects.DataViews.Bytes)
    (out : Trail Log) (dest : TypedCallback.Target) : Prop :=
  Flow.VM.Trace (runner mode).expand
    (Flow.VM.start (dispatch p mode c k f le mem) ⟨initial,[]⟩)
    (Flow.VM.start (.done (out.result,dest)) ⟨out.heap,out.events.reverse⟩)

theorem checked_iff :
    Checked p mode c k f little mem out dest ↔
    Trace (respond mode) c (read p k f little mem) (machine p mode c) initial out ∧
      destination p c out = some dest ∧ matched c.exit out.result ∧ Observations p mode c out := by
  rw [Checked,Flow.VM.execution_iff,dispatch,Flow.Runs.bind_iff,
    Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨status,s,ran,readLast⟩
    rw [Flow.Runs.read_iff,Flow.Runs.bind_iff] at readLast
    obtain ⟨d,u,observed,done⟩ := readLast
    obtain ⟨found,exit,checks,rfl⟩ := conclude_iff.mp observed
    cases done
    dsimp only at found exit checks
    rw [List.reverse_reverse] at found checks
    exact ⟨ran,found,exit,checks⟩
  · rintro ⟨ran,found,exit,checks⟩
    refine ⟨_,_,ran,Flow.Runs.read_iff.mpr (Flow.Runs.bind_iff.mpr ⟨dest,_,?_,.done⟩)⟩
    apply conclude_iff.mpr
    dsimp only
    rw [List.reverse_reverse]
    exact ⟨found,exit,checks,rfl⟩

def Run (p : TypedCallback.Program) (mode : Bool) (c : Call)
    (k : Element) (f : Factory) (le : Bool) (mem : Objects.DataViews.Bytes) : Prop :=
  Inherited (p.sample.request.layout k f) c.method ∧
    ∃ out dest, Checked p mode c k f le mem out dest ∧ dest.Real k le

theorem run_iff (ready : Prepared p.sample k f little mem) :
    Run p mode c k f little mem ↔ TypedCallback.Run p mode c k f little mem := by
  have ok := supported ready mode c
  constructor
  · rintro ⟨method,out,dest,done,actual⟩
    obtain ⟨run,sink,exit,tests⟩ := checked_iff.mp done
    have steps := (Flow.Callback.Typed.trace_iff ok).mp run
    refine ⟨method,out,dest,sink,actual,steps,fun _ seen => physical ready steps seen,?_,exit,tests⟩
    intro event seen call named
    obtain ⟨prior,answer,t,hit,_⟩ := run.called ok seen named
    exact ⟨prior,_,bound hit⟩
  · rintro ⟨method,out,dest,sink,actual,steps,_,_,exit,tests⟩
    exact ⟨method,out,dest,checked_iff.mpr
      ⟨(Flow.Callback.Typed.trace_iff ok).mpr steps,sink,exit,tests⟩,actual⟩

end JsProof.Test262.TypedCallbackComposition
