import ObjectTemporalRenderFields
import ObjectTemporalDurationParse
import ObjectExoticPrimitive
import ObjectIntlDurationRecord

/-!
The diagnostic interpolation of an unmodified, non-negative Temporal.Duration first tries toString, not valueOf. Restrict to already split subsecond fields and check the automatic ISO spelling by a fresh parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Label
open Values (Text)
open Temporal.Render (decimal fraction)
open Temporal.DurationLiteral (parse Parsed parsed)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (FromObject)

def component (v : Int) (unit : Nat) :=
  if v = 0 then [] else decimal v.toNat ++ [unit]

def stamp (d : Record) : Text :=
  let date := component d.years 89 ++ component d.months 77 ++
    component d.weeks 87 ++ component d.days 68
  let clock := component d.hours 72 ++ component d.minutes 77
  let ns := ((d.milliseconds.toNat*1000)+d.microseconds.toNat)*1000+d.nanoseconds.toNat
  let seconds := if d.seconds = 0 ∧ ns = 0 ∧ (date ≠ [] ∨ clock ≠ []) then []
    else decimal d.seconds.toNat ++ fraction .auto ns ++ [83]
  80 :: date ++ (if clock ++ seconds = [] then [] else 84 :: clock ++ seconds)

def limited (d : Record) :=
  d.fields.all (fun n => decide (0 ≤ n ∧ n < 1000000)) &&
    decide (d.milliseconds < 1000 ∧ d.microseconds < 1000 ∧ d.nanoseconds < 1000)

def checked (d : Record) := limited d && decide (parse (stamp d) = some d)

-- Project the argument, its intrinsic prototype, the two candidate methods
-- and Object.prototype. The slot payload stays in the receiver's world.
def proto : Object :=
  (({prototype:=some 4} : Object).put toStringKey (.data (.object 2) true false true)).put
    valueOfKey (.data (.object 3) true false true)

def world (d : Record) : Heap Record :=
  ⟨[{prototype:=some 1},proto,{},{},{}],d⟩

def ops : Conversion.Operations Record where
  get h i k := Objects.get (fun _ _ _ u => (.typeError,u)) h i k (.object i) 3
  callable _ v := decide (v = .object 2 ∨ v = .object 3)
  call h f t xs := match f,t,xs with
    | .object 2,.object 0,[] => some (.normal (.primitive (.text (stamp h.extra))),h)
    | .object 3,.object 0,[] => some (.typeError,h)
    | _,_,_ => none

structure Printed (d : Record) : Prop where
  fields : ∀ n ∈ d.fields, 0 ≤ n ∧ n < 1000000
  split : d.milliseconds < 1000 ∧ d.microseconds < 1000 ∧ d.nanoseconds < 1000
  roundTrip : Parsed (stamp d) d
  interpolation : FromObject ops 0 (world d) 0 (some .string)
    (.normal (.primitive (.text (stamp d))),world d)
  valueOf : ops.call (world d) (.object 3) (.object 0) [] = some (.typeError,world d)

theorem prints {d} (yes : checked d = true) : Printed d := by
  rw [checked,Bool.and_eq_true,limited,Bool.and_eq_true] at yes
  refine ⟨(Temporal.Duration.all_check _).mp yes.1.1,of_decide_eq_true yes.1.2,
    parsed (of_decide_eq_true yes.2),?_,rfl⟩
  apply Conversion.Exotic.fromObject_iff.mp
  rfl

end Label

end JsProof.Objects.Intl.Duration.Render
