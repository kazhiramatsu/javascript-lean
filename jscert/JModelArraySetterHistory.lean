import JModelArraySetterHoist
import JModelArraySetterSite

/-! Split a script at a specific occurrence with the same registry,
handler and heap on both sides of its observed call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

open SetterScripts (Statement)
variable {xs ys : List Statement} {s : Statement} {c : CallbackScripts.Call} {want : Expect}

def Trace (fs : Table) (m : SetterScripts.Machine) (xs : List Statement)
    (z : SetterScripts.Machine) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (command fs) xs) m)
    (Flow.VM.start (.done ()) z)

theorem trace_iff : Trace fs m xs z ↔ SetterScripts.Sequence fs m xs z :=
  (Flow.Linear.Commands.series_trace (walk:=SetterScripts.execute fs) (command_effect fs)
    (fun _ => rfl) (fun _ _ _ => rfl) xs).trans SetterScripts.execute_iff

theorem append : Trace fs m (xs ++ ys) z ↔
    ∃ u, Trace fs m xs u ∧ Trace fs u ys z := Flow.Series.trace_append

theorem select : Trace fs m (xs ++ s :: ys) z ↔
    ∃ u v, Trace fs m xs u ∧ Runs machine (command fs s) u () v ∧ Trace fs v ys z := by
  rw [append]
  constructor
  · rintro ⟨u,past,future⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons] at future
    obtain ⟨v,run,more⟩ := future
    exact ⟨_,_,past,run,Flow.VM.execution_iff.mpr more⟩
  · rintro ⟨u,v,past,run,future⟩
    refine ⟨_,past,?_⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
    exact ⟨_,run,Flow.VM.execution_iff.mp future⟩

theorem observation : Trace fs m (xs ++ .observe c want :: ys) z ↔
    ∃ atCall r start tr after, Trace fs m xs atCall ∧
      Runs machine (request c) atCall.heap r start ∧
      Monitored atCall.entries fs r start tr ∧ Runs machine (observe tr.result want) tr.heap () after ∧
      Trace fs {atCall with heap := after} ys z := by
  rw [select]
  constructor
  · rintro ⟨atCall,after,early,hit,rest⟩
    obtain ⟨out,post,seen,attempt,finish,rfl⟩ := statement.mp hit
    obtain ⟨r,start,tr,ready,ran,bound,eq⟩ := attempt
    cases eq
    refine ⟨_,_,_,_,_,early,?_,monitored_iff.mpr ⟨ran,bound⟩,?_,rest⟩
    · rw [runs_iff,request_effect]
      exact ready
    · rw [runs_iff,observe_effect,finish]; rfl
  · rintro ⟨atCall,r,start,tr,after,early,ready,ran,seen,rest⟩
    rw [runs_iff,request_effect] at ready
    rw [runs_iff,observe_effect] at seen
    obtain ⟨_,finish,eq⟩ := Assign.map_some seen
    cases eq
    obtain ⟨steps,bound⟩ := monitored_iff.mp ran
    exact ⟨_,_,early,statement.mpr
      ⟨_,_,_,⟨_,_,_,ready,steps,bound,rfl⟩,finish,rfl⟩,rest⟩

theorem handled {reason} (ok : Trace fs m (xs ++ .observe c (.throws reason) :: ys) z) :
    ∃ atCall r start tr, Trace fs m xs atCall ∧
      Runs machine (request c) atCall.heap r start ∧
      Monitored atCall.entries fs r start tr ∧ SearchEffects.matchesError tr.heap reason tr.result = true ∧
      Trace fs {atCall with heap := tr.heap} ys z := by
  obtain ⟨atCall,r,start,tr,after,early,input,done,seen,rest⟩ := observation.mp ok
  rw [runs_iff,observe_effect,Expect.finish] at seen
  cases hit : SearchEffects.matchesError tr.heap reason tr.result with
  | false => rw [hit] at seen; cases seen
  | true =>
    rw [hit] at seen
    cases seen
    exact ⟨_,_,_,_,early,input,done,hit,rest⟩

end JsProof.JSCert.Registered.ArraySetterVM
