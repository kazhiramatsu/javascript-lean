import FlowLegacyCallerProjection

/-!
One certificate witnesses the distinct active and missing outcomes
and the exception from the restricted host. No Script asserting
success via these hosts can be accepted in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LegacyCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ArgumentProbes (activation arg fn invoke)
open LegacyCaller (Host Form Answer Role Receiver parseProgram check)
variable {host : Host} {strict helper : Bool} {p : Script} {s t : World}

open DescriptorScripts (Modes)

def Completes (strict helper : Bool) (p : Script) : Prop :=
  strict = false ∧ helper = false ∧ p.beginValue = false ∧
  Trace (run .active strict p) (initial p) .returned
    ⟨2,some p.form.receiver,[.outer,.inner,.outer],true⟩ ∧
  Trace (run .missing strict p) (initial p) .returned ⟨1,none,[.inner,.outer],true⟩ ∧
  ∃ t, Trace (run .restricted strict p) (initial p) .typeError t

theorem completes_iff : Completes strict helper p ↔ LegacyCaller.Completes strict helper p := by
  rw [Completes,LegacyCaller.Completes,returned_iff,returned_iff,blocked_iff]

theorem single :
    LegacyCaller.accepts strict p = true ↔ Completes strict false p := by
  constructor
  · intro yes; exact completes_iff.mpr (LegacyCaller.accepted yes)
  · intro yes
    obtain ⟨_,_,seed,live,absent,_⟩ := completes_iff.mp yes
    rw [LegacyCaller.accepts,LegacyCaller.checkOne,LegacyCaller.checkOne,seed,live,absent]
    rfl

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes strict helper p

theorem pass_iff {src : String} : Pass helper strict src ↔ LegacyCaller.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => completes_iff

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Script}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      completes_iff.mpr (LegacyCaller.sound (p := actual) (m := m)
        (helper := helper) evaluated strict required)⟩

theorem Pass.replay {src : String} (ok : Pass helper strict src) :
    strict = false ∧ helper = false ∧
      ∃ ts p, LexedWith SearchScripts.lexAll strict src ts ∧
        parseProgram ts = some p ∧ LegacyCaller.accepts strict p = true := by
  obtain ⟨ts,p,scan,parsed,ok⟩ := ok
  have silent := ok.1
  have standard := ok.2.1
  subst strict
  subst helper
  exact ⟨rfl,rfl,ts,p,scan,parsed,single.mpr ok⟩

end JsProof.Test262.LegacyCallerComposition
