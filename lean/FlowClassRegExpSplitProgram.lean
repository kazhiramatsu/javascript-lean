import FlowClassRegExpSplitRows

/-! Start from the shared initial realm. The setup and row history run
    in the heap left by the declaration sequence. The saved splitter
    description is carried across the entire history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

def program (locate : Locate) (p : Program) : ScriptCode Unit :=
  (declarations p.declarations).bind fun _ => .read fun x =>
    frame.embed ((entry locate x p.receiver p.target).bind fun s => rows s p.rows)

def ExecutedFile (locate : Locate) (p : Program) (h : World) : Prop :=
  ∃ x, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program locate p) initial) (Flow.VM.start (.done ()) x) ∧ x.heap = h

theorem executed_iff {locate p h} :
    ExecutedFile locate p h ↔
      ∃ x s t, Loaded initial p.declarations x ∧
        Runs machine (entry locate x p.receiver p.target) x.heap s t ∧ History s t p.rows h := by
  constructor
  · rintro ⟨z,trace,rfl⟩
    obtain ⟨_,x,head,more⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨u,run,eq⟩ := frame.frame.mp (Runs.read_iff.mp more)
    obtain ⟨s,t,ready,done⟩ := Runs.bind_iff.mp run
    subst z
    exact ⟨x,s,t,load_iff.mp head,ready,rows_iff.mp done⟩
  rintro ⟨x,s,t,head,ready,done⟩
  exact ⟨{x with heap := h},Flow.VM.execution_iff.mpr (.bind (load_iff.mpr head) (.read
    (frame.frame.mpr ⟨h,.bind ready (rows_iff.mpr done),rfl⟩))),rfl⟩

def Complete (p : Program) := ∃ h, ExecutedFile borrowedOwner p h

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨h,ran⟩
    obtain ⟨x,s,t,first,setup,last⟩ := executed_iff.mp ran
    exact ⟨x,s,t,h,first,entry_iff.mp setup,last⟩
  rintro ⟨x,s,t,h,first,setup,last⟩
  exact ⟨h,executed_iff.mpr ⟨x,s,t,first,entry_iff.mpr setup,last⟩⟩

theorem declared {x ds y} (read : Loaded x ds y) : load x ds = some y := by
  induction read with
  | nil => rfl
  | cons init _ _ ih =>
    have get := Flow.Linear.runs_iff.mp (start_iff.mpr init)
    rw [start_effect] at get
    rw [load,get]
    exact ih

abbrev Trace := ExecutedFile ownOwner

theorem trace_exact {p h} : Trace p h ↔ evaluateScript p = some h := by
  rw [Trace,executed_iff,evaluateScript]
  constructor
  · rintro ⟨x,s,t,first,site,done⟩
    rw [Flow.Linear.runs_iff,entry_effect] at site
    rw [declared first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [site]
    exact rows_exact.mp (rows_iff.mpr done)
  intro hit
  obtain ⟨x,first,more⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨s,t⟩,site,done⟩ := Assign.bind_some_iff.mp more
  exact ⟨x,s,t,loaded first,Flow.Linear.runs_iff.mpr ((entry_effect ..).trans site),history done⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,ran⟩
    rw [check,trace_exact.mp ran]
    rfl
  intro ok
  cases hit : evaluateScript p with
  | none => rw [check,hit] at ok; cases ok
  | some t => exact ⟨t,trace_exact.mpr hit⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
