import FlowEvalPreflightBoundary
import Test262EvalPreflight

/-!
The outer read binds the entire inner argument to its actual body.
Every required caller obtains a trace from the initial realm without
an input witness for the final state. Its projection agrees with the
prior evaluator in both directions. Engine discrepancies remain a
separate comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


open FunctionAccess (Mode)
open EvalPreflight (lex read check)
variable {m : Mode} {src : String}

def Observed (caller : Bool) (p : Scenario) :=
  ∃ s c t z, Trace (run caller p) (initial p.shell) (s,c,t) z

theorem observed_iff (caller : Bool) (p : Scenario) :
    Observed caller p ↔ EvalPreflight.Observed caller p := by
  constructor
  · rintro ⟨s,c,t,_,run⟩
    obtain ⟨g,w,_⟩ := run_iff.mp run
    exact ⟨_,_,_,_,w⟩
  · rintro ⟨_,_,_,_,w⟩
    exact ⟨_,_,_,_,complete.mpr w⟩

theorem check_iff (p : EvalPreflight.Program) :
    check p = true ↔ ∀ caller, p.mode.includes caller = true → Observed caller p.test := by
  rw [EvalPreflight.check_iff]
  exact forall_congr' fun caller => imp_congr_right fun _ => (observed_iff caller p.test).symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass_iff : Pass m strict src ↔ EvalPreflight.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun caller => imp_congr_right fun _ => observed_iff caller _

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := EvalPreflight.read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true :=
  EvalPreflight.replay (pass_iff.mp ok)

theorem effects (ok : Pass m caller src) :
    ∃ ts p g s c t, LexedWith lex caller src ts ∧ EvalPreflight.Read.script ts = some (p,[]) ∧
      EvalPreflight.Read.admitted m p = true ∧ p.shell.typed p.call p.body = true ∧
      Trace (run caller p) (initial p.shell) (s,c,t) {t with globalObj := g} ∧
      Trace (EvalTransfer.perform (EvalPreflight.engine p.shell.place) (emit p.shell.place)
        true ⟨caller,p.call.direct⟩ (.primitive (.text p.call.text))) s (EvalResult.transfer c) t ∧
      EvalPreflight.Result caller p g s c t := by
  obtain ⟨ts,p,g,s,c,t,tokens,parsed,admitted,shape,res⟩ :=
    EvalPreflight.Pass.effects (pass_iff.mp ok)
  exact ⟨_,_,_,_,_,_,tokens,parsed,admitted,shape,complete.mpr res.toWitness,
    (EvalTransfer.perform_iff (modeled _)).mpr res.applied,res⟩

end JsProof.Test262.EvalPreflightComposition
