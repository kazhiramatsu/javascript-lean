import Test262SmPromiseReactionRead

/-!
Ordinary cases derive both Script rules from one certificate. GetV has its own certificate with strict receiver semantics. Host permissions are outside the parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p v, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p v

theorem checked {raw header body : String} {ts p} {strict : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) := by
  obtain ⟨v,ran⟩ := approved_iff.mp ok
  exact ⟨ts,p,v,lexedWith lex bind comment tokens strict,parsed,ran⟩

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved false p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  apply checked bind comment tokens parsed
  cases p with
  | getV => cases ok
  | all => exact ok
  | reaction _ _ c => cases c <;> exact ok

def onlyStrict : Program → Bool
  | .getV .. => true
  | _ => false

theorem checked_getV {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : (onlyStrict p && approved true p) = true) :
    Pass true (script true raw) := by
  rw [Bool.and_eq_true] at ok
  exact checked bind comment tokens parsed ok.2

theorem strict_only {p : Program} (yes : onlyStrict p = true) : approved false p = false := by
  cases p with
  | getV => rfl
  | _ => cases yes

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,v,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr ⟨v,checked⟩⟩

end JsProof.Test262.SmPromiseReaction
