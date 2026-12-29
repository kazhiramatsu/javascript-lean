import Test262UriOctetsRead

/-!
Source-level correspondence for retained two-, three- and four-byte sequences. Steps covers every continuation and the final comparison after the last increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)
open UriCodec (Mode escape Decodes)
open UriSurrogates (Make make_one make_two decoder)
open UriLiteral (Call)
open NumericSpaces (Steps)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.every (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Counted p.width.expected ∧
      ∀ a b, Live p.width a b → Visit p a b := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run.totals.1 ▸ run.count,fun _ _ => run.rows⟩

theorem Runs.supplementary (run : Runs ⟨m,.four⟩) (live : Live .four a b)
    (third : cont c) (fourth : cont d) : Four m a b c d := by
  have row := run.rows live
  change Formatted b ∧ Steps _ 192 128 at row
  have nested := row.2.bounds.2 _ third.1 third.2
  exact nested.2.bounds.2 _ fourth.1 fourth.2

end JsProof.Test262.UriOctets
