import FlowClassStringLoanSequence
import FlowClassStringRecipeTrace
import Test262StringConcat

/-! Each argument is evaluated once and converted once, including
    repeated references. The execution records the receiver event
    followed by one text event per argument in the original order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringConcat.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (State World)
open StringCoercion (Call Frame)
open StringCoercion.ScopeFlow (arguments arguments_iff)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (strings string_models)
open StringBuild (capacity)
open StringLoan.GuardFlow (Step Models)
open Values (Datum Text)

def accept (out : Strings.Build.Report State) : Flow.Linear.Code World Datum :=
  match out.result with
  | .value s => .done (.text s)
  | _ => .blocked "expected successful concat"

theorem accept_iff {out h d t} :
    Runs machine (accept out) h d t ↔
      ∃ s, out.result = .value s ∧ d = .text s ∧ h = t := by
  constructor
  · intro ran
    unfold accept at ran
    split at ran
    next s eq => cases ran; exact ⟨s,eq,rfl,rfl⟩
    next => cases ran
  rintro ⟨s,eq,rfl,rfl⟩
  rw [accept,eq]
  exact .done

def step : Step := fun ms c =>
  (arguments site c).bind fun a =>
    (Flow.TextRecipe.compile (strings ms) (ops ms)
      (method.recipe capacity a.1 a.2)).bind accept

theorem models : Models step Answer := by
  intro h ms c d t
  rw [step,Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,vs⟩,start,ready,run⟩
    obtain ⟨⟨finish,after,all⟩,u,called,done⟩ := Runs.bind_iff.mp run
    obtain ⟨s,eq,rfl,rfl⟩ := accept_iff.mp done
    obtain ⟨exec,last⟩ := (Flow.TextRecipe.run_iff (string_models _)).mp called
    change finish = _ at eq
    change after = _ at last
    subst finish after
    have ran := Strings.Build.run_iff.mpr exec
    obtain ⟨valid,x,pos,events,converted,next,eq⟩ := Strings.Build.receiver_iff.mp ran
    have more := Strings.Build.concat_iff.mp next
    subst all
    have startCall := arguments_iff.mp ready
    refine ⟨r,vs,start,x,pos,s,events,startCall,valid,converted,more,
      exec,rfl,Strings.Build.normal_text ran,?_⟩
    obtain ⟨_,_,_,_,actuals⟩ := startCall
    exact more.count.trans (arity actuals)
  rintro ⟨r,vs,start,x,pos,s,events,ready,_,_,_,exec,rfl,_⟩
  exact ⟨(r,vs),start,arguments_iff.mpr ready,.bind
    ((Flow.TextRecipe.run_iff (string_models _)).mpr ⟨exec,rfl⟩) .done⟩

def Complete (p : Program) :=
  StringBuild.Listed .concat ∧ StringLoan.GuardFlow.Complete site initial step p

theorem complete_iff {p} : Complete p ↔ Verified p :=
  and_congr_right (fun _ => StringLoan.GuardFlow.complete_iff models)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringConcat.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringConcat.ConcatFlow
