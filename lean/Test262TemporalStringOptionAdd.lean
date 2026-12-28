import Test262TemporalStringOptionPeriod
import ObjectTemporalAddResult

/-!
Read every field of the result through the helper projection or require
the exact epoch of a zoned return. A duration operand has its own brand
and a zero offset. Only the constrain policy is implemented here.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted)

def Expected.check : Expected → Payload → Bool
  | .components h xs,v => TemporalHelpers.check v h xs
  | .epoch n,.zonedUTC value => decide (value = n)
  | .epoch _,_ => false

inductive SeenResult : Expected → Payload → Prop where
  | fields {h xs v} : TemporalHelpers.Matches v h xs → SeenResult (.components h xs) v
  | time {n} : SeenResult (.epoch n) (.zonedUTC n)

theorem observed {exp : Expected} {v : Payload} (h : exp.check v = true) :
    SeenResult exp v := by
  unfold Expected.check at h
  split at h
  · exact .fields (TemporalHelpers.matches_check h)
  · have eq := of_decide_eq_true h
    cases eq
    exact .time
  · cases h

def add (p : Program) (a b : Point) (sub : Bool) (exp : Expected) :=
  utcOnly p.input && decide (a.offset = 0 ∧ b.offset = 0 ∧ p.reply = ascii "constrain") &&
  (duration b).any fun d => (Objects.Temporal.Add.compute a.payload sub d).any exp.check

structure Addition (p : Program) (a b : Point) (sub : Bool) (exp : Expected)
    (v : Payload) : Prop where
  iso : utcOnly p.input = true
  offsets : a.offset = 0 ∧ b.offset = 0
  policy : p.reply = ascii "constrain"
  value : ∃ d, b.payload = .duration d ∧ Objects.Temporal.Add.Added a.payload sub d v
  observed : SeenResult exp v

variable {p : Program} {a b : Point} {sub : Bool} {exp : Expected} {v : Payload}

theorem added (ok : add p a b sub exp = true) : ∃ v, Addition p a b sub exp v := by
  obtain ⟨pre,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨zone,args⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨x,y,policy⟩ := of_decide_eq_true args
  cases k : duration b <;> rw [k] at test
  · cases test
  rename_i d
  rw [Option.any_some] at test
  cases t : Objects.Temporal.Add.compute a.payload sub d <;> rw [t] at test
  · cases test
  exact ⟨_,zone,⟨x,y⟩,policy,⟨d,payload k,Objects.Temporal.Add.computed t⟩,observed test⟩

theorem Addition.valid (h : Addition p a b sub exp v) : v.valid = true := by
  obtain ⟨_,_,result⟩ := h.value
  exact result.valid

theorem Addition.argument (h : Addition p a b sub exp v) : b.payload.family = .duration := by
  obtain ⟨_,eq,_⟩ := h.value
  rw [eq]
  rfl

end JsProof.Test262.TemporalStringOption
