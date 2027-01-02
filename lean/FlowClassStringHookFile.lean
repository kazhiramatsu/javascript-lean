import FlowClassStringHookObserve
import FlowClassStringHookPrepare

/-! Preparation and dispatch compose on the same heap. The saved
    cut identifies the receiver, the pre-call argument bounds, and any
    newly allocated exception across both protocol editions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def program (version : Strings.Protocol.Edition) (p : Program) :
    Code (World × Objects.Completion (Option V)) :=
  (preparePlan p).bind fun _ => .read fun h =>
  (Flow.StringProtocol.run version (table p.body) (ops p.body) p.input).bind fun out =>
    .done (h,out)

def Trace (version : Strings.Protocol.Edition) (p : Program) (h : World)
    (r : Strings.Protocol.Result State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program version p) StringScripts.initial)
    (Flow.VM.start (.done (h,r.1)) r.2)

theorem trace_iff {version p h r} : Trace version p h r ↔ Ready p h ∧ Execute version p h r := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff,Execute,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,built,call⟩
    obtain ⟨_,_,sent,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp call)
    cases done
    exact ⟨prepared_iff.mp built,sent⟩
  rintro ⟨built,sent⟩
  exact ⟨_,_,prepared_iff.mpr built,Runs.read_iff.mpr (.bind sent .done)⟩

def Complete (p : Program) : Prop :=
  ∃ h, StringEdition.Listed p.method ∧
    (∀ version, Trace version p h (outcome p h)) ∧
    Runs machine (get 23 (property p.method)) h (lookupResult h p.body).1
      (lookupResult h p.body).2 ∧
    Observations p h (outcome p h)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨h,m,runs,read,ok⟩
    exact ⟨h,m,(trace_iff.mp (runs .es2025)).1,(lookup_iff (p := p)).mp read,
      fun version => execute_iff.mp (trace_iff.mp (runs version)).2,observes_iff.mp ok⟩
  rintro ⟨h,m,built,read,sent,ok⟩
  exact ⟨h,m,fun version => trace_iff.mpr ⟨built,execute_iff.mpr (sent version)⟩,
    (lookup_iff (p := p)).mpr read,observes_iff.mpr ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringHook.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringHook.HookFlow
