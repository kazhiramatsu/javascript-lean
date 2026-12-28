import Test262ReferenceMissingRead

/-!
Source proofs retain the expected error class, exact execution and absence of accidental global properties. A strict-only callback is separate from the common two-mode property tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceMissing
open Values (Text)
open GeneratorMeta (V key ascii str num fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open EvalResult (Site Engine)
open AnnexProperty (allowed permit)


def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
    (p.onlyStrict = false ∨ strict = true) ∧ Matches p ∧
    run strict p = some (finish p) ∧ (finish p).node 0 = some global

theorem pass {raw header body : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : succeeds strict p = true) : Pass strict (script strict raw) := by
  obtain ⟨mode,matchError⟩ := succeeds_iff.mp ran
  exact ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,
    mode,matchError,passed ran⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) := by
  apply pass bind comment tokens parsed
  cases strict
  · exact (Bool.and_eq_true_iff.mp ran).1
  · exact (Bool.and_eq_true_iff.mp ran).2

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : strictCheck p = true) : Pass true (script true raw) :=
  pass bind comment tokens parsed (Bool.and_eq_true_iff.mp ran).2

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,seen,read,mode,matchError,_⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr read,succeeds_iff.mpr ⟨mode,matchError⟩⟩

end JsProof.Test262.ReferenceMissing
