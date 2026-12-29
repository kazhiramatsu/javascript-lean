import Test262Uint8HexReject

/-!
Proof boundary for a fresh ordinary Script realm. The modes share every operation and differ only in the explicit strict directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Hex
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)


def Pass (array strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs array p

theorem verified {raw header body : String} {ts p array}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved array p = true) (strict : Bool) :
    Pass array strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass array strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved array p = true := by
  obtain ⟨ts,p,spelling,parsed,effects⟩ := ok
  exact ⟨ts,p,spelling,parsed,approved_iff.mpr effects⟩

theorem Pass.probes (ok : Pass array strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      p.isEmpty = false ∧ helper p = array ∧ ∀ q ∈ p, ∃ out, run q.input = some out ∧
      Called q.input out ∧ Observed q.claim out := by
  obtain ⟨ts,p,spelling,parsed,profile,nonempty,done⟩ := ok
  refine ⟨ts,p,spelling,parsed,nonempty,profile,?_⟩
  intro q mem
  obtain ⟨out,step,hit⟩ := done.each mem
  exact ⟨out,call_iff.mpr step,step,hit⟩

theorem successful_counts
    (step : Called (.setFromHex b s) (.stored out report)) :
    report.read = 2*report.written ∧ report.written ≤ b.view.length ∧
    report.read ≤ s.length ∧ out.view.length = b.view.length ∧
    out.bytes.length = b.bytes.length := by
  cases step with
  | store _ decode written =>
    obtain ⟨_,rfl,rfl,_⟩ := written.normal
    obtain ⟨limits,count⟩ := decode.bounds
    exact ⟨count,limits.writes,limits.chars,written.unchanged⟩

theorem success_bytes {id : Nat} (step : Called (.fromHex s) (.fresh xs)) :
    ∃ h, Objects.Buffers.Move.paint id 0 xs Objects.DataViews.zeros = some h ∧
      ∀ le, Points id le h 0 xs := by
  cases step with
  | factory _ _ created =>
    cases created with
    | success _ image =>
      have src := image.source id
      rw [Target.bytes,Target.full,List.nil_append,List.append_nil] at src
      exact src

end JsProof.Test262.Uint8Hex
