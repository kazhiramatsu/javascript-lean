import FlowClassStringPatternOrderInit
import FlowClassStringReplaceProtocol

/-! Object search operands dispatch identically under both editions.
    Keep the final heap, the full returned completion, and the list
    of attempted callback indices. A caught conversion is required
    to precede every callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternOrder.OrderFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringSplitOrder (Entries Methods protocol)
open StringSplitOrder.OrderFlow (source source_iff table table_models)
open StringPatternBorrow (initial)
open StringPatternBorrow.BorrowFlow (lookup lookup_iff)
open StringPatternObject.ObjectFlow (receiver_iff)

open Objects.Strings.Protocol (Edition)
open Flow.CallReplacement (dispatch dispatched dispatch_exact)

def call (ed : Edition) (x : Invocation) :=
  dispatch ed (table x.methods) (protocol x.methods) x.request

theorem call_iff {ed x h out t} :
    Flow.Runs machine (call ed x) h out t ↔
      (∀ ver, Strings.Replacement.Dispatched ver (protocol x.methods) x.request h out) ∧
        out.heap = t := by
  constructor
  · intro run
    have concrete := (dispatch_exact (table_models x.methods)).mp run
    refine ⟨?_,concrete.2⟩
    apply both
    cases ed <;> exact concrete.1
  rintro ⟨all,rfl⟩
  exact (dispatched (table_models x.methods)).mpr ⟨all ed,rfl⟩

abbrev Log := Strings.Functional.Trace State

def see (out : Log) : Expected → Code Unit
  | .returned s => expectTrue (decide (out.result = .normal s))
  | .caught s =>
    (expectTrue (decide (out.result = .throwValue (.primitive (.text s))))).bind fun _ =>
      expectTrue out.attempted.isEmpty

theorem see_effect (out e h) : Confirms h (see out e) (accepts out e) := by
  cases e with
  | returned => exact Confirms.test ..
  | caught => exact (Confirms.test ..).conj (Confirms.test ..)

theorem observed_iff {out e} : accepts out e = true ↔ Observed out e := by
  refine ⟨observed,?_⟩
  intro seen
  cases seen with
  | value ok => exact decide_eq_true ok
  | thrown ok empty => rw [accepts,empty,decide_eq_true ok]; rfl

def program (ed : Edition) (p : Program) : Code Log :=
  (setup p.setup).bind fun x =>
    (call ed x).bind fun out => (see out p.expected).bind fun _ => .done out

def Trace (ed : Edition) (p : Program) (out : Log) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program ed p) initial) (Flow.VM.start (.done out) out.heap)

theorem trace_iff {ed p out} :
    Trace ed p out ↔ Runs p.setup out ∧ Observed out p.expected := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,h,start,tail⟩
    obtain ⟨log,u,act,next⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨_,_,seen,done⟩ := Flow.Runs.bind_iff.mp next
    cases done
    exact ⟨⟨x,h,setup_iff.mp start,(call_iff.mp act).1⟩,
      observed_iff.mp ((see_effect ..).run.mp seen).1⟩
  rintro ⟨⟨x,h,start,all⟩,obs⟩
  exact ⟨x,h,setup_iff.mpr start,.bind (call_iff.mpr ⟨all,rfl⟩)
    (.bind ((see_effect ..).run.mpr ⟨observed_iff.mpr obs,rfl⟩) .done)⟩

def Complete (p : Program) := ∃ out, ∀ ed, Trace ed p out

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨out,all⟩ => ⟨out,trace_iff.mp (all .es2025)⟩,
    fun ⟨out,ok⟩ => ⟨out,fun _ => trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternOrder.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternOrder.OrderFlow
