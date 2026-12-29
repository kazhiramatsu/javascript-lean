import Test262ErrorAbruptRead

/-!
Each assertion is attached to its exception constructor, with an executable and relational interpretation. The two fixed forEach clients have unconditional proofs after complete syntax recognition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)

def approved : Program → Bool
  | .bare | .each => true
  | .calls cs => !cs.isEmpty && cs.all agrees

def Observed : Program → Prop
  | .bare => ∀ strict, Bare strict
  | .each => receivers.length = 6 ∧ ∀ p ∈ receivers, p.Refused initial
  | .calls cs => (!cs.isEmpty) = true ∧ ∃ t, Sequence initial cs t

theorem approved_iff {p : Program} : approved p = true ↔ Observed p := by
  cases p with
  | bare => exact ⟨fun _ => unbound,fun _ => rfl⟩
  | each => exact ⟨fun _ => each _,fun _ => rfl⟩
  | calls cs =>
    change (!cs.isEmpty && cs.all agrees) = true ↔ _
    rw [Bool.and_eq_true,sequence_iff boot]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed p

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

theorem Pass.effects (ok : Pass strict source)
    (calls : ∀ ts, LexedWith lex strict source ts → parse ts = some (.calls checks)) :
    ∃ t, Sequence initial checks t := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  cases Option.some.inj (read.symm.trans (calls ts spell))
  exact run.2

end JsProof.Test262.ErrorAbrupt
