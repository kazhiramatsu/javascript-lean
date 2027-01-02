import FlowEvalBuiltinRun

/-!
Source-level equivalence with the same ordinary, propertyHelper and
private-name profiles. The last store is fixed by the program itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

open EvalBuiltin (lex parse approved)

theorem approved_iff : approved profile p = true ↔ Runs profile strict p :=
  EvalBuiltin.approved_iff.trans runs_iff.symm

def Pass (profile : Profile) (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs profile strict p

theorem pass_iff {src} : Pass profile strict src ↔ EvalBuiltin.Pass profile strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => runs_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {src} (ok : Pass profile strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved profile p = true := by
  obtain ⟨ts,p,spell,parsed,run⟩ := ok
  exact ⟨ts,p,spell,parsed,(approved_iff (strict:=strict)).mpr run⟩

theorem Pass.private_source {src} (ok : Pass .direct strict src) :
    ∃ ts, LexedWith lex strict src ts ∧ parse ts = some (.invalidPrivate (ascii "o.#f")) ∧
      Trace (resolve (ascii "o.#f") []) EvalBuiltin.localObject.2
        .syntaxError EvalBuiltin.localObject.2 := by
  obtain ⟨ts,spell,parsed,ran⟩ := (pass_iff.mp ok).private_source
  exact ⟨ts,spell,parsed,by rw [Trace,trace_iff,resolve_eq]; exact ran⟩

end JsProof.Test262.EvalBuiltinComposition
