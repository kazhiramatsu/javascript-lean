import FlowClassRegExpDirectionSteps
import Test262RegExpDirectionalVar

/-! A single trace spans declaration instantiation and the entire script.
    Its exact form uses descriptor checks and no extra allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectionalVar.BindingFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpDirectional (Expected)
open RegExpDirectional.DirectionFlow (create create_iff exec exec_iff send send_iff
  exact_exec exact_send inspectPlan inspect_iff inspect_exact)
open StringBoundGlobal

abbrev fresh : Env := {heap := StringPattern.initial}

def program (precise : Bool) (p : Program) (layouts : List (List Object)) : Command Unit :=
  (heap.embed (GlobalFlow.declarations (names p))).bind fun _ => body precise p layouts

def Complete (p : Program) : Prop :=
  hasTest p = true ∧ ∃ layouts t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program false p layouts) fresh) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨yes,layouts,t,ran⟩
    obtain ⟨_,u,first,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    obtain ⟨h,load,rfl⟩ := heap.frame.mp first
    exact ⟨yes,h,t,fun _ => GlobalFlow.declarations_iff.mp load,body_iff.mp ⟨_,last⟩⟩
  rintro ⟨yes,h,t,decl,events⟩
  obtain ⟨layouts,ran⟩ := body_iff.mpr events
  exact ⟨yes,layouts,t,Flow.VM.execution_iff.mpr
    (.bind (heap.frame.mpr ⟨h,GlobalFlow.declarations_iff.mpr (decl false),rfl⟩) ran)⟩

def Trace (p : Program) (t : Env) :=
  hasTest p = true ∧ Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program true p []) fresh) (Flow.VM.start (.done ()) t)

theorem trace_iff {p t} : Trace p t ↔ start p = some t := by
  constructor
  · rintro ⟨yes,ran⟩
    obtain ⟨_,u,first,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    obtain ⟨h,load,rfl⟩ := heap.frame.mp first
    rw [start,yes]
    exact Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr
      ⟨h,GlobalFlow.declarations_exact.mp load,body_exact.mp last⟩⟩
  intro ok
  obtain ⟨_,yes,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,decl,last⟩ := Assign.bind_some_iff.mp next
  exact ⟨GeneratorMeta.guarded yes,Flow.VM.execution_iff.mpr (.bind
    (heap.frame.mpr ⟨h,GlobalFlow.declarations_exact.mpr decl,rfl⟩) (body_exact.mpr last))⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,ran⟩
    rw [check,trace_iff.mp ran]
    rfl
  intro yes
  cases eq : start p with
  | none => rw [check,eq] at yes; cases yes
  | some t => exact ⟨t,trace_iff.mpr eq⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpDirectionalVar.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := checked_iff.mp ok
  exact pass_iff.mpr ⟨a,b,ts,p,l,r,verified w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.RegExpDirectionalVar.BindingFlow
