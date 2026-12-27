import Test262ForOfLiveRead
import Test262ForOfLiveEffects

/-!
A complete Script, including every assertion, initial write, guarded
update, shift and final count. The source certificate contains the full
lexeme and program values. Evaluation does not consult the path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
def fresh : Collection → Bool
  | .array _ => true
  | .keyed _ xs => xs.isEmpty

theorem fresh_valid {c} (ok : fresh c = true) : c.Valid := by
  cases c with
  | array => exact True.intro
  | keyed paired xs => cases xs <;> first | exact True.intro | cases ok

def check (p : Program) : Bool := fresh p.literal && (execute p).isSome

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p xs t, LexedWith lex strict source ts ∧ read ts = some p ∧
    fresh p.literal = true ∧ History p xs t

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨empty,ok⟩ := ok
  cases run : execute p with
  | none => rw [run] at ok; cases ok
  | some r =>
    obtain ⟨xs,t⟩ := r
    exact ⟨ts,p,xs,t,lexedWith lex bind comment tokens strict,parsed,empty,history_iff.mp run⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p xs t, LexedWith lex strict source ts ∧ read ts = some p ∧
      check p = true ∧ execute p = some (xs,t) ∧ xs.length = p.count ∧
      t.count = p.count ∧ t.data.Valid ∧ t.data.kind = p.literal.kind ∧
      Pull t.data t.cursor .done := by
  obtain ⟨ts,p,xs,t,lexed,parsed,empty,h⟩ := ok
  have applied := history_iff.mpr h
  refine ⟨ts,p,xs,t,lexed,parsed,?_,applied,h.result (fresh_valid empty)⟩
  rw [check,empty,applied]
  rfl

end JsProof.Test262.ForOf.Live
