import FlowEvalGlobalRun
import Test262EvalGlobal

/-!
The helper flag and mode check remain part of source acceptance.
The single-function and var forms execute verifyProperty. The
multiple-declaration form checks both calls without that helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalGlobalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store globals readGlobal
  readGlobal_eq)
variable {s t u w z : State} {caller strict direct : Bool} {x : String} {v : V}
open EvalGlobal (Scenario Claim Prior Attributes)
variable {p : Scenario} {program : EvalGlobal.Code} {claim : Claim}


open FunctionAccess (Mode)
open EvalGlobal (lex read check)
variable {m : Mode} {helper : Bool} {src : String}

def Observed (caller : Bool) (p : Scenario) := ∃ v z, Trace (run caller p) {} v z

theorem observed_iff (caller : Bool) (p : Scenario) :
    Observed caller p ↔ EvalGlobal.Observed caller p := by
  constructor
  · rintro ⟨v,z,ran⟩
    obtain ⟨s,t,u,w,history⟩ := run_iff.mp ran
    exact ⟨_,_,_,_,_,_,history⟩
  · rintro ⟨z,s,t,u,w,v,history⟩
    exact ⟨_,_,run_iff.mpr ⟨_,_,_,_,history⟩⟩

theorem check_iff (p : EvalGlobal.Program) :
    check p = true ↔ ∀ caller, p.mode.includes caller = true → Observed caller p.test := by
  rw [EvalGlobal.check_iff]
  exact forall_congr' fun caller => imp_congr_right fun _ => (observed_iff caller p.test).symm

def Pass (helper : Bool) (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read helper m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass_iff : Pass helper m strict src ↔ EvalGlobal.Pass helper m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun caller => imp_congr_right fun _ => observed_iff caller _

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read helper m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass helper m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := EvalGlobal.read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read helper .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass helper .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay (ok : Pass helper m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read helper m ts = some p ∧
      check p = true :=
  EvalGlobal.replay (pass_iff.mp ok)

theorem effects (ok : Pass helper m caller src) :
    ∃ ts p s t u w z v, LexedWith lex caller src ts ∧ EvalGlobal.Read.script ts = some (p,[]) ∧
      EvalGlobal.Read.admitted helper m p = true ∧ EvalGlobal.Recovered p.call.text p.code ∧
      Trace (run caller p) {} v z ∧ EvalGlobal.Witness caller p s t u w z v ∧
      Trace (EvalTransfer.perform EvalGlobal.engine emit true ⟨caller,p.call.direct⟩
        (.primitive (.text p.call.text))) s (.normal v) w := by
  obtain ⟨ts,p,s,t,u,w,z,v,tokens,parsed,accepted,code,history,ran⟩ :=
    EvalGlobal.Pass.effects (pass_iff.mp ok)
  exact ⟨_,_,_,_,_,_,_,_,tokens,parsed,accepted,code,run_iff.mpr ⟨_,_,_,_,history⟩,
    history,(EvalTransfer.perform_iff modeled).mpr ran⟩

end JsProof.Test262.EvalGlobalComposition
