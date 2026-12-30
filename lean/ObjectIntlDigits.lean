import ObjectIntlConstraint
import ObjectArraySearchWindow

/-!
ECMA-402 (2026) §§9.2.14 and 16.1.2. Numeric digit bounds are
checked on the JS Number before flooring. This layer handles an
ordinary, non-compact formatter, omitted minimumIntegerDigits and
trailingZeroDisplay, and an already valid rounding mode. Inputs are
the results of the ordinary option reads, before digit interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits
open Values (Number)
open Constraint (within Bounded)
open ArraySearch (toLength truncate)

inductive Priority where
  | auto | more | less
  deriving Repr, Lean.ToExpr, DecidableEq

def Priority.label : Priority → String
  | .auto => "auto"
  | .more => "morePrecision"
  | .less => "lessPrecision"

structure Input where
  low : Option Number := none
  high : Option Number := none
  first : Option Number := none
  last : Option Number := none
  increment : Option Number := none
  priority : Priority := .auto
  deriving Repr, Lean.ToExpr, DecidableEq

structure Limits where
  low : Nat
  high : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def Limits.decimal : Limits := ⟨0,3⟩
def Limits.currency (n : Nat) : Limits := ⟨n,n⟩

def increments := [1,2,5,10,20,25,50,100,200,250,500,1000,2000,2500,5000]

def valid (lo hi : Nat) : Option Number → Bool
  | none => true
  | some n => within lo hi n

def Allowed (lo hi : Nat) (v : Option Number) := ∀ x, v = some x → Bounded lo hi x

theorem valid_iff {lo hi v} : valid lo hi v = true ↔ Allowed lo hi v := by
  cases v with
  | none => exact ⟨fun _ _ bad => (nomatch bad),fun _ => rfl⟩
  | some n =>
    rw [valid,Constraint.within_iff]
    refine ⟨?_,fun yes => yes _ rfl⟩
    rintro h x eq
    cases eq
    exact h

def rounded (n : Number) := toLength (truncate n)
def option (v : Option Number) (fallback : Nat) := (v.map rounded).getD fallback

theorem integer {n : Nat} (small : n ≤ ArraySearch.limit) :
    rounded (.ofNat n) = n := ArraySearch.length_nat small

theorem floor {x : Number} {units : Nat}
    (known : x.finiteUnits = some (false,units))
    (bounded : units / 2^1074 ≤ ArraySearch.limit) : rounded x = units / 2^1074 := by
  rw [rounded,ArraySearch.trunc_finite known]
  change min _ _ = _
  exact Nat.min_eq_left bounded

def Input.step (a : Input) := option a.increment 1
def Input.accepts (a : Input) := valid 1 5000 a.increment && increments.any (fun x => decide (a.step = x))
def Input.hasSD (a : Input) := a.first.isSome || a.last.isSome
def Input.needSD (a : Input) := a.hasSD || decide (a.priority ≠ .auto)
def Input.needFD (a : Input) := !a.hasSD || decide (a.priority ≠ .auto)

def Input.significant (a : Input) : Limits := ⟨option a.first 1,option a.last 21⟩

def Input.fraction (a : Input) (d : Limits) : Limits :=
  let upper := if a.step = 1 then d.high else d.low
  match a.low,a.high with
  | none,none => ⟨d.low,upper⟩
  | some l,none => ⟨rounded l,max upper (rounded l)⟩
  | none,some u => ⟨min d.low (rounded u),rounded u⟩
  | some l,some u => ⟨rounded l,rounded u⟩

def Input.goodSD (a : Input) :=
  valid 1 21 a.first && valid a.significant.low 21 a.last

def Input.goodFD (a : Input) :=
  valid 0 100 a.low && valid 0 100 a.high &&
  match a.low,a.high with
  | some l,some u => decide (rounded l ≤ rounded u)
  | _,_ => true

structure Parts where
  fraction : Option Limits
  significant : Option Limits
  step : Nat
  priority : Priority
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.parts (a : Input) (d : Limits) : Parts :=
  ⟨if a.needFD then some (a.fraction d) else none,
    if a.needSD then some a.significant else none,a.step,a.priority⟩

inductive Reason where
  | increment | significant | fraction | kind | equalDigits
  deriving Repr, Lean.ToExpr, DecidableEq

def Reason.typeError : Reason → Bool
  | .kind => true
  | _ => false

def check (a : Input) (d : Limits) : Except Reason Parts :=
  if !a.accepts then .error .increment
  else if a.needSD && !a.goodSD then .error .significant
  else if a.needFD && !a.goodFD then .error .fraction
  else if a.step ≠ 1 ∧ a.needSD = true then .error .kind
  else if a.step ≠ 1 ∧ (a.fraction d).low ≠ (a.fraction d).high then .error .equalDigits
  else .ok (a.parts d)

end JsProof.Objects.Intl.Digits
