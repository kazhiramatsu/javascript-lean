import Test262UriWriteRead

/-!
Both program orientations and all selectable columns. The table can be any non-empty dense list of appropriate units within Array length limits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape)
open UriEncode (Spelled cont trail two three four)
open UriBits (Extract extract)
open UriSurrogates (Make make_one make_two encoder indexed array)
open UriLiteral (Call)
open UriOctets (Val num op Exact Formatted format left right)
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
      0 < p.plan.calls ∧ ∀ i j, p.plan.start ≤ i → i < p.plan.stop →
        j < p.plan.width → Cell p.mode p.plan i j := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run.calls.1,fun _ _ => run.every⟩

theorem Runs.high (ok : Runs ⟨m,.highs xs⟩)
    (lo : 0xD800 ≤ i) (hi : i < 0xDC00) (jlt : j < xs.length) :
    ReadAt xs j xs[j] ∧ Pair m i xs[j] := by
  obtain ⟨_,hit⟩ := ok.every lo hi jlt
  exact hit

theorem Runs.low (ok : Runs ⟨m,.lows xs⟩)
    (lo : 0xDC00 ≤ i) (hi : i < 0xE000) (jlt : j < xs.length) :
    ReadAt xs j xs[j] ∧ Pair m xs[j] i := by
  obtain ⟨_,hit⟩ := ok.every lo hi jlt
  exact hit

end JsProof.Test262.UriWrite
