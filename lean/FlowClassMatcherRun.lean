import FlowClassMatcherInstall
import FlowClassMatcherDispatch

/-! Both editions reach the same final realm in the object-pattern case.
    Invalid literals and non-global methods stop before setup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMatcher.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open StringFlags (Scope Realm prototype)
open StringFlags.FlagFlow (handler handles lookup_iff probe probe_iff allocation)
open RegExpContext.ContextFlow (Plan heapCell allocate)

def program (ed : Strings.Protocol.Edition) (p : Script) : Plan Unit :=
  (expectTrue (p.rx.valid && p.method.global)).bind fun _ =>
    (build p).bind (dispatch ed p)

def Trace (ed : Strings.Protocol.Edition) (p : Script) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program ed p) initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {ed p t} : Trace ed p t ↔
    p.rx.valid = true ∧ p.method.global = true ∧
    ∃ i r, Prepared p i r ∧ Recorded p i r t.heap ∧ t.scope = r.scope := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,ok,next⟩
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp ok
    obtain ⟨rx,m⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨i,r,made,read⟩ := Flow.Runs.bind_iff.mp next
    exact ⟨rx,m,i,r,build_iff.mp made,dispatch_iff.mp read⟩
  rintro ⟨rx,m,i,r,made,read⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rx,m⟩,rfl⟩,
    .bind (build_iff.mpr made) (dispatch_iff.mpr read)⟩

theorem editions {a b p t} : Trace a p t ↔ Trace b p t :=
  trace_iff.trans trace_iff.symm

theorem recording_iff {ed p} : (∃ t, Trace ed p t) ↔ Captured p := by
  constructor
  · rintro ⟨t,done⟩
    obtain ⟨rx,m,i,r,start,ok,_⟩ := trace_iff.mp done
    exact ⟨rx,m,StringEdition.listed _,i,r,t.heap,start,ok⟩
  rintro ⟨rx,m,_,i,r,t,start,ok⟩
  exact ⟨⟨t,r.scope⟩,trace_iff.mpr ⟨rx,m,i,r,start,ok,rfl⟩⟩

end JsProof.Test262.StringMatcher.MatcherFlow
