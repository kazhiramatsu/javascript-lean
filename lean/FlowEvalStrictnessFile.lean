import FlowEvalStrictnessSequence
import Test262EvalStrictness

/-!
All scenarios start at the ordinary realm with the ReferenceError
constructor installed. Plans enter declarations, execute the decoded
unit under direct or indirect strictness, and perform the post-call
reads. A file still has to cover every mode required by its metadata.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}
open EvalStrictness (UnitBody readBody start reference throwMissing ctor errWorld afterBlock caught
    Increment Scenario)


open FunctionAccess (Mode)
open EvalStrictness (lex read check)
variable {m : Mode} {src : String}

def execute (caller : Bool) : Scenario → Code State Unit
  | .scopeProbe direct text => scope ⟨caller,direct⟩ text
  | .strictProbe text => write caller text
  | .sequence x y z => count caller x y z

def Observed (caller : Bool) (test : Scenario) :=
  ∃ t, Trace (execute caller test) start () t

theorem observed_iff (caller : Bool) (test : Scenario) :
    Observed caller test ↔ EvalStrictness.Observed caller test := by
  cases test with
  | scopeProbe =>
    constructor
    · rintro ⟨_,h⟩;exact (scope_iff.mp h).2
    · intro h;exact ⟨_,scope_iff.mpr ⟨rfl,h⟩⟩
  | strictProbe =>
    constructor
    · rintro ⟨_,h⟩;exact (write_iff.mp h).2
    · intro h;exact ⟨_,write_iff.mpr ⟨rfl,h⟩⟩
  | sequence => exact count_observed

theorem check_iff (p : EvalStrictness.Program) :
    check p = true ↔ ∀ caller, p.mode.includes caller = true → Observed caller p.test := by
  rw [EvalStrictness.check_iff]
  exact forall_congr' fun caller => imp_congr_right fun _ => (observed_iff caller p.test).symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass_iff : Pass m strict src ↔ EvalStrictness.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun caller => imp_congr_right fun _ => observed_iff caller _

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := EvalStrictness.read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true :=
  EvalStrictness.replay (pass_iff.mp ok)

theorem effects (ok : Pass m strict src) :
    ∃ ts test t, LexedWith lex strict src ts ∧ EvalStrictness.Read.script ts = some (test,[]) ∧
      EvalStrictness.Read.admitted m test = true ∧ Trace (execute strict test) start () t ∧
      EvalStrictness.Observed strict test := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨outer,admitted,_⟩ := EvalStrictness.read_iff.mp parsed
  obtain ⟨t,run⟩ := result _ mode
  exact ⟨_,_,_,tokens,outer,admitted,run,(observed_iff _ _).mp ⟨t,run⟩⟩

end JsProof.Test262.EvalStrictnessComposition
