import ObjectTemporalDurationLiteral

/-!
An ordered uppercase ISO duration fragment. Date M and time M have
distinct meanings. A single T opens the clock part and must be followed
by a unit. Only the final time unit may have a fractional part. No
coefficient is carried into an earlier, explicitly specified unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationLiteral
open Values (Text)

inductive Column where
  | year | month | week | day | hour | minute | second
  deriving Repr

def Column.order : Column → Nat
  | .year => 1 | .month => 2 | .week => 3 | .day => 4
  | .hour => 5 | .minute => 6 | .second => 7

def Column.scale : Column → Nat
  | .hour => 3600 | .minute => 60 | .second => 1
  | _ => 0

def unit : Bool → Nat → Option Column
  | false,89 => some .year
  | false,77 => some .month
  | false,87 => some .week
  | false,68 => some .day
  | true,72 => some .hour
  | true,77 => some .minute
  | true,83 => some .second
  | _,_ => none

def set (d : Duration) (z : Int) : Column → Duration
  | .year => {d with years := z}
  | .month => {d with months := z}
  | .week => {d with weeks := z}
  | .day => {d with days := z}
  | .hour => {d with hours := z}
  | .minute => {d with minutes := z}
  | .second => {d with seconds := z}

def enter (prev : Nat) (xs : Text) : Bool × Text :=
  if 4 < prev then (true,xs)
  else match xs with
    | 84::rest => (true,rest)
    | _ => (false,xs)

def read (prev : Nat) (xs : Text) : Option (Column × Field × Text) := do
  let (time,t) := enter prev xs
  let (f,u,t) ← field t
  let k ← unit time u
  guard (prev < k.order)
  if f.part.isSome then guard (time && t.isEmpty)
  return (k,f,t)

def put (neg : Bool) (d : Duration) (k : Column) (f : Field) : Duration :=
  let t := set d (magnitude neg f.value) k
  match f.part with
  | none => t
  | some ns => clock neg t (ns*k.scale)

def parts (neg : Bool) : Nat → Nat → Duration → Text → Option Duration
  | 0,_,_,_ => none
  | fuel+1,prev,d,xs => do
    let (k,f,t) ← read prev xs
    if t.isEmpty then return put neg d k f
    parts neg fuel k.order (put neg d k f) t

def sign : Text → Option (Bool × Text)
  | 80::xs | 43::80::xs => some (false,xs)
  | 45::80::xs => some (true,xs)
  | _ => none

def parse (xs : Text) : Option Duration := do
  let (neg,t) ← sign xs
  parts neg 7 0 {} t

inductive Components (neg : Bool) : Nat → Duration → Text → Duration → Prop where
  | last {p d xs k f} : read p xs = some (k,f,[]) → Components neg p d xs (put neg d k f)
  | step {p d xs k f c t out} : read p xs = some (k,f,c::t) →
      Components neg k.order (put neg d k f) (c::t) out → Components neg p d xs out

def Parsed (xs : Text) (d : Duration) :=
  ∃ neg t, sign xs = some (neg,t) ∧ Components neg 0 {} t d

theorem components {neg n p d xs out} (ok : parts neg n p d xs = some out) :
    Components neg p d xs out := by
  induction n generalizing p d xs with
  | zero => cases ok
  | succ n ih =>
    rw [parts] at ok
    cases h : read p xs with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨k,f,t⟩ := pair
      rw [h] at ok
      cases t with
      | nil => cases ok; exact .last h
      | cons c t => exact .step h (ih ok)

theorem parsed {xs d} (ok : parse xs = some d) : Parsed xs d := by
  unfold parse at ok
  cases h : sign xs with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨neg,t⟩ := pair
    rw [h] at ok
    exact ⟨neg,t,h,components (n := 7) ok⟩

end JsProof.Objects.Temporal.DurationLiteral
