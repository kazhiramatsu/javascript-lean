import FlowClassStringPatternAddition

/-! Run each replacement expression on the previous result heap and
    keep the same regexp identity across all template rows. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternTemplate.TemplateFlow
open Objects
open Flow.Linear (machine effect sequence)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code fire fires)
open RegExpProtocol (Instance)
open StringPatternReplace (text)
open StringPatternReplace.ReplaceFlow (build build_iff verify verify_iff getMethod getMethod_iff)
open Values (Text)

open StringPattern.PatternFlow (matcher matcher_models)

def command (s : Text) (r : Instance) (q : Row) : Code Unit :=
  (getMethod s).bind fun _ =>
    (argument q.expr).bind fun v =>
      verify (matcher r) (StringPattern.matchesOps r) r s v q.want

theorem command_iff {s r q h t} :
    Flow.Runs machine (command s r q) h () t ↔ Step s r h q t := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,found,rest⟩
    obtain ⟨v,w,read,call⟩ := Flow.Runs.bind_iff.mp rest
    exact ⟨u,v,w,getMethod_iff.mp found,argument_iff.mp read,
      (verify_iff (lib := StringPattern.matchesOps r) (matcher_models r) fires).mp call⟩
  rintro ⟨u,v,w,found,read,call⟩
  exact ⟨(),u,getMethod_iff.mpr found,.bind (argument_iff.mpr read)
    ((verify_iff (lib := StringPattern.matchesOps r) (matcher_models r) fires).mpr call)⟩

theorem rows_iff {s r h qs t} :
    Flow.Runs machine (Flow.Series.compile (command s r) qs) h () t ↔ Runs s r h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro seen; cases seen; exact .done
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      exact .more (command_iff.mp first) (ih.mp rest)
    intro seen
    cases seen with
    | more head rest => exact ⟨_,command_iff.mpr head,ih.mpr rest⟩

def program (p : Program) : Code Unit :=
  (build p.regexp).bind fun r => Flow.Series.compile (command p.text r) p.rows

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) StringPatternBorrow.initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨r,h,start,rows⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    exact ⟨r,h,t,build_iff.mp start,rows_iff.mp rows⟩
  rintro ⟨r,h,t,start,rows⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind (build_iff.mpr start) (rows_iff.mpr rows))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternTemplate.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternTemplate.TemplateFlow
