import FlowClassStringConcatForward

/-! Both branches give composed machine traces. The retained checkpoints
    also constrain intermediate states and the exact exception log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringConcatEffect.EffectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect)
open StringCalls.Parser (datum)
open StringConcat (site callSite method initial)
open StringSplitOrder (ops Methods)
open StringSplitOrder.OrderFlow (methods models strings string_models)
open Values (Text Datum)

open StringCoercion.ScopeFlow (heap)
open StringLoan.GuardFlow (prepare prepare_iff)

def retain (b : Box) : Code Unit :=
  (launch b).bind fun _ =>
  (StringConcat.ConcatFlow.step [] b.call).bind fun _ =>
  (inspect b).bind fun _ =>
  extract.bind fun out =>
    match out with
    | .normal (.primitive (.text s)) => expectTrue (Harness.strict (.text s) (.text b.expected))
    | _ => .blocked "expected the original string"

def Retained (b : Box) (z : World) :=
  keep b z ∧ Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (retain b) initial) (Flow.VM.start (.done ()) z)

theorem retained_iff {b z} : Retained b z ↔ Kept b z := by
  refine ⟨fun all => keep_iff.mp all.1,fun evidence => ⟨keep_iff.mpr evidence,?_⟩⟩
  obtain ⟨start,⟨d,call⟩,observe,read,_,test⟩ := keep_iff.mpr evidence
  exact Flow.VM.execution_iff.mpr (.bind start (.bind call (.bind observe (.bind read test))))

def forwardCall (p : Forward) (ms : Methods) : Code Unit :=
  (forwardArgs p.args).bind fun vs =>
  (invoke ms vs).bind fun out =>
    match out.result with
    | .throwValue (.primitive (.text s)) => handle p s
    | _ => .blocked "expected a thrown string"

def forwardProgram (p : Forward) : Flow.Linear.Code StringCoercion.Frame Unit :=
  (prepare site p.scope).bind fun _ => .read fun f => heap.embed (forwardCall p f.methods)

def Handled (p : Forward) (z : World) :=
  ∃ f vs h log,
    Runs machine (prepare site p.scope) ⟨initial,[]⟩ () f ∧
    Runs machine (forwardArgs p.args) f.heap vs h ∧
    Runs machine (invoke f.methods vs) h ⟨.throwValue (.primitive (.text p.expected)),z,log⟩ z ∧
    Runs machine (handle p p.expected) z () z ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (forwardProgram p) ⟨initial,[]⟩)
      (Flow.VM.start (.done ()) ⟨z,f.methods⟩)

theorem handled_iff {p z} : Handled p z ↔ Caught p z := by
  constructor
  · rintro ⟨f,vs,h,log,start,args,failed,seen,_⟩
    obtain ⟨a,b,c,_⟩ := handler_iff.mp seen
    exact ⟨f,vs,h,log,prepare_iff.mp start,forward_iff.mp args,failed_iff.mp failed,a,b,c⟩
  rintro ⟨f,vs,h,log,start,args,failed,a,b,c⟩
  have first := prepare_iff.mpr start
  have values := forward_iff.mpr args
  have fail := failed_iff.mpr failed
  have caught := (handler_iff (p := p) (msg := p.expected)).mpr ⟨a,b,c,rfl⟩
  refine ⟨f,vs,h,log,first,values,fail,caught,Flow.VM.execution_iff.mpr ?_⟩
  exact .bind first (.read (heap.frame.mpr ⟨z,.bind values (.bind fail caught),rfl⟩))

def Complete (p : Program) :=
  StringBuild.Listed .concat ∧
    ∃ z, match p with | .retain b => Retained b z | .handle x => Handled x z

theorem complete_iff {p} : Complete p ↔ Verified p := by
  apply and_congr_right
  intro _
  apply exists_congr
  intro _
  cases p with
  | retain => exact retained_iff
  | handle => exact handled_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringConcatEffect.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringConcatEffect.EffectFlow
