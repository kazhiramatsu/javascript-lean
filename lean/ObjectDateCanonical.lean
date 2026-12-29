import ObjectTemporalDateSyntax
import ObjectTemporalRenderFields
import ObjectDateTimeClip
import ObjectAssignPlan

/-!
ECMA-262 §§21.4.1.32, 21.4.3.2. An independent civil scanner proposes
a date and clock. Require the exact canonical UTC spelling of all fields
and zeroes for every omitted component. Offset alternatives and legacy
heuristics are outside this reader. Time values beyond the allowed range
still have a spelling and yield an invalid Date.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.Dates.Canonical
open Values (Text Number)
open Temporal.Rounding (Civil)
open Temporal.Render (combined)

def candidate (s : Text) : Option Civil := do
  let f ← Temporal.ISO.full true s
  return ⟨← f.date,← f.time⟩

abbrev complete (s : Text) (c : Civil) : Prop :=
  s = combined .milli c ++ [90] ∨
  (c.time.millisecond = 0 ∧ (s = combined .second c ++ [90] ∨
   (c.time.second = 0 ∧ s = combined .minute c ++ [90])))

abbrev stamp (s : Text) (c : Civil) (ms : Int) : Prop :=
  c.date.valid = true ∧ c.time.valid = true ∧
  c.time.microsecond = 0 ∧ c.time.nanosecond = 0 ∧
  c.epoch = ms * 1000000 ∧ complete s c

def admitted (s : Text) (c : Civil) (ms : Int) := decide (stamp s c ms)

theorem admitted_iff {s c ms} : admitted s c ms = true ↔ stamp s c ms :=
  ⟨of_decide_eq_true,decide_eq_true⟩

def parse (s : Text) : Option Epoch := do
  let c ← candidate s
  let ms := c.epoch / 1000000
  if admitted s c ms then return Epoch.clip ms else none

def Parsed (s : Text) (e : Epoch) :=
  ∃ c ms, candidate s = some c ∧ stamp s c ms ∧ e = Epoch.clip ms

theorem parsed {s e} (ok : parse s = some e) : Parsed s e := by
  unfold parse at ok
  obtain ⟨c,found,ok⟩ := Assign.bind_some_iff.mp ok
  dsimp only at ok
  cases a : admitted s c (c.epoch / 1000000) with
  | false => rw [a] at ok; cases ok
  | true => rw [a] at ok; cases ok; exact ⟨_,_,found,admitted_iff.mp a,rfl⟩

theorem Parsed.exec {s e} (pre : Parsed s e) : parse s = some e := by
  obtain ⟨c,n,found,rule,rfl⟩ := pre
  have aligned : c.epoch / 1000000 = n := by
    rw [rule.2.2.2.2.1,Int.mul_ediv_cancel _ (by decide : (1000000:Int) ≠ 0)]
  unfold parse
  rw [found]
  change (if admitted s c (c.epoch / 1000000) then some (Epoch.clip (c.epoch / 1000000)) else none) = _
  rw [aligned,ite_eq_left (admitted_iff.mpr rule)]

theorem parse_iff {s e} : parse s = some e ↔ Parsed s e := ⟨parsed,Parsed.exec⟩

theorem unique {s a b} (x : Parsed s a) (y : Parsed s b) : a = b :=
  Option.some.inj (x.exec.symm.trans y.exec)

theorem Parsed.valid {s e} (pre : Parsed s e) : e.Valid := by
  obtain ⟨_,n,_,_,rfl⟩ := pre
  exact Epoch.clipped n

def number : Epoch → Number
  | .invalid => .nan
  | .finite ms => .ofInt ms

theorem Parsed.clipped {s e} (pre : Parsed s e) : TimeClip.Clips (number e) e := by
  apply TimeClip.run_iff.mp
  cases e with
  | invalid => rfl
  | finite => exact TimeClip.exact pre.valid

end JsProof.Objects.Dates.Canonical
