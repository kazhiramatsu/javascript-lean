import ObjectTemporalFractionalDigitsRound

/-!
Fixed precision emits a decimal separator and exactly n digits for
n > 0. Read the output back through the ISO grammar and recover the
truncated payload. For durations the nanosecond case retains the
original units, and coarser values require signed rebalancing.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FractionalDigits
open Values (Number Text)
open Render (Precision decimal digits)
open Rounding (Civil)
open StringPrecision (Setting Printed printValue)

def fraction (n x : Nat) : Text :=
  if n = 0 then [] else 46 :: (digits 9 x).take n

theorem fraction_length {n : Nat} (ok : n ≤ 9) (x : Nat) :
    (fraction n x).length = if n = 0 then 0 else n + 1 := by
  have pad : n ≤ (digits 9 x).length := by
    simp only [digits,List.length_append,List.length_replicate]
    cases Nat.le_total (decimal x).length 9 with
    | inl small => rw [Nat.sub_add_cancel small]; exact ok
    | inr big => exact Nat.le_trans (Nat.le_trans ok big) (Nat.le_add_left _ _)
  unfold fraction
  split
  · rfl
  · simp only [List.length_cons,List.length_take,Nat.min_eq_left pad]

def clock (n : Nat) (t : Time) :=
  Render.time .second t ++ fraction n (Render.subsecond t)

def both (n : Nat) (c : Civil) := Render.date c.date ++ [84] ++ clock n c.time

def encode (n : Nat) : Payload → Option Text
  | .instant x => (Rounding.utc x).map (fun c => both n c ++ [90])
  | .zonedUTC x => (Rounding.utc x).map (fun c => both n c ++ Options.ascii "+00:00[UTC]")
  | .time t => some (clock n t)
  | .dateTime d t => some (both n ⟨d,t⟩)
  | _ => none

def matchesISO (n : Nat) (v : Payload) (s : Text) :=
  decide (encode n v = some s) &&
    (ISO.convert v.family s).any (fun r => decide (r.zone = .utc) && Render.equal r.payload v)

structure Encoded (n : Nat) (v : Payload) (s : Text) : Prop where
  exact : encode n v = some s
  parsed : ISO.Parsed v.family s ⟨v,.utc⟩

theorem encoded {n v s} (h : matchesISO n v s = true) : Encoded n v s := by
  obtain ⟨out,parse⟩ := Bool.and_eq_true_iff.mp h
  cases hit : ISO.convert v.family s with
  | none => rw [hit] at parse; cases parse
  | some r =>
    rw [hit] at parse
    obtain ⟨zone,payload⟩ := Bool.and_eq_true_iff.mp parse
    have eq : r = ⟨v,.utc⟩ := by rw [← Render.same payload,← of_decide_eq_true zone]
    exact ⟨of_decide_eq_true out,ISO.parsed (hit.trans (congrArg some eq))⟩

def span (n : Nat) (d : Duration) : Text :=
  let x := (StringPrecision.secondsNS d).natAbs
  let sign := if d.fields.any (fun t => decide (t < 0)) then [45] else []
  sign ++ [80] ++ StringPrecision.prefixDate d ++ [84] ++ StringPrecision.prefixTime d ++
    decimal (x / 1000000000) ++ fraction n (x % 1000000000) ++ [83]

def matchesFixed (n : Nat) (v : Payload) (s : Text) : Bool :=
  match v with
  | .duration d =>
    if n = 9 then decide (span n d = s)
    else (StringPrecision.rounded .trunc d (step n)).any (fun u => decide (span n u = s))
  | _ => (trim n v).any (fun w => w.valid && matchesISO n w s)

inductive Fixed (n : Nat) (v : Payload) (s : Text) : Prop where
  | iso {w} : Rounded n v w → w.valid = true → Encoded n w s → Fixed n v s
  | full {d} : v = .duration d → n = 9 → span n d = s → Fixed n v s
  | period {d u} : v = .duration d → n ≠ 9 → StringPrecision.Balanced .trunc d (step n) u →
      span n u = s → Fixed n v s

theorem fixed_width {n v s} (ok : matchesFixed n v s = true) : Fixed n v s := by
  unfold matchesFixed at ok
  split at ok
  · rename_i d
    split at ok
    · exact .full rfl (by assumption) (of_decide_eq_true ok)
    · rename_i ne
      cases h : StringPrecision.rounded .trunc d (step n) <;> rw [h] at ok
      · cases ok
      exact .period rfl ne (StringPrecision.balanced (positive n) h) (of_decide_eq_true ok)
  · cases hit : trim n v with
    | none => rw [hit] at ok; cases ok
    | some w =>
      rw [hit] at ok
      obtain ⟨valid,form⟩ := Bool.and_eq_true_iff.mp ok
      exact .iso (rounded hit) valid (encoded form)

end JsProof.Objects.Temporal.FractionalDigits
