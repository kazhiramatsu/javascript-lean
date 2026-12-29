import ObjectIteratorLimit
import Test262Number

/-! Numeric and string gates for the Stage 3 iterator-includes and
iterator-chunking proposals. Integral Number checks are performed on
the exact finite binary64 numerator with no ToNumber or ToPrimitive. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
namespace JsProof.Objects.Iteration.Proposal
open Values
open JsProof.Test262.NumberOps (Exact scale scale_pos numerator isInteger isInteger_iff)

def integer (x : Datum) : Option Int :=
  if isInteger x then (numerator x).map (· / (scale : Int)) else none

theorem integral {x : Datum} {z : Int} : integer x = some z ↔ Exact x z := by
  have read {k : Int} (eq : Exact x k) : integer x = some k := by
    rw [integer,eq.integer,ite_eq_left rfl,eq]
    exact congrArg some (Int.mul_ediv_cancel k (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt scale_pos)))
  constructor
  · intro got
    have yes : isInteger x = true := by
      cases test : isInteger x with
      | true => rfl
      | false => rw [integer,test] at got; cases got
    obtain ⟨k,eq⟩ := (isInteger_iff x).mp yes
    cases Option.some.inj (got.symm.trans (read eq))
    exact eq
  · exact read

inductive Request where
  | includes (item skip : Value)
  | chunks (size : Value)
  | windows (size undersized : Value)
  deriving Repr, Lean.ToExpr

inductive Plan where
  | search (item : Value) (skip : Guard.Limit)
  | chunks (size : Nat)
  | windows (size : Nat) (undersized : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Fault where
  | typeError | rangeError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Verdict where
  | accept (plan : Plan)
  | reject (cause : Fault)
  deriving Repr, DecidableEq

def finiteSkip (v : Value) (x : Datum) : Verdict :=
  match integer x with
  | none => .reject .typeError
  | some k =>
    if 0 ≤ k ∧ k ≤ 9007199254740991 then .accept (.search v (.finite k.toNat))
    else .reject .rangeError

def search (v : Value) : Value → Verdict
  | .primitive .undef => .accept (.search v (.finite 0))
  | .primitive (.number x) =>
    if x = .posInfinity then .accept (.search v .unbounded)
    else if x = .negInfinity then .reject .rangeError
    else finiteSkip v (.number x)
  | _ => .reject .typeError

def withSize (size : Value) (valid : Nat → Verdict) : Verdict :=
  match size with
  | .primitive x =>
    match integer x with
    | none => .reject .typeError
    | some k =>
      if 1 ≤ k ∧ k ≤ 4294967295 then valid k.toNat else .reject .rangeError
  | _ => .reject .typeError

def onlyFull : Text := [111,110,108,121,45,102,117,108,108]
def allowPartial : Text := [97,108,108,111,119,45,112,97,114,116,105,97,108]

def window (option : Value) (n : Nat) : Verdict :=
  if option = .undef ∨ option = .primitive (.text onlyFull) then .accept (.windows n false)
  else if option = .primitive (.text allowPartial) then .accept (.windows n true)
  else .reject .typeError

def validate : Request → Verdict
  | .includes v skip => search v skip
  | .chunks size => withSize size (fun n => .accept (.chunks n))
  | .windows size mode => withSize size (window mode)

theorem exact_skip {n : Number} {z : Int} (value : Exact (.number n) z) (v : Value) :
    validate (.includes v (.primitive (.number n))) =
      if 0 ≤ z ∧ z ≤ 9007199254740991 then .accept (.search v (.finite z.toNat))
      else .reject .rangeError := by
  have a : n ≠ .posInfinity := by intro eq; cases eq; cases value
  have b : n ≠ .negInfinity := by intro eq; cases eq; cases value
  rw [validate,search,ite_eq_right a,ite_eq_right b,finiteSkip,integral.mpr value]

theorem exact_size {x : Datum} {z : Int} (value : Exact x z) (valid : Nat → Verdict) :
    withSize (.primitive x) valid =
      if 1 ≤ z ∧ z ≤ 4294967295 then valid z.toNat else .reject .rangeError := by
  rw [withSize,integral.mpr value]

theorem invalid_size {x : Datum} (bad : isInteger x = false) (valid : Nat → Verdict) :
    withSize (.primitive x) valid = .reject .typeError := by
  rw [withSize,integer,bad]
  rfl

theorem special (v : Value) :
    validate (.includes v .undef) = .accept (.search v (.finite 0)) ∧
    validate (.includes v (.primitive (.number .negZero))) = .accept (.search v (.finite 0)) ∧
    validate (.includes v (.primitive (.number .posInfinity))) = .accept (.search v .unbounded) ∧
    validate (.includes v (.primitive (.number .negInfinity))) = .reject .rangeError ∧
    validate (.includes v (.primitive (.number .nan))) = .reject .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem no_coercion (v mode : Value) (i : ObjectId) :
    validate (.includes v (.object i)) = .reject .typeError ∧
    validate (.chunks (.object i)) = .reject .typeError ∧
    validate (.windows (.object i) mode) = .reject .typeError :=
  ⟨rfl,rfl,rfl⟩

theorem limits :
    validate (.chunks (.primitive (.number (.ofNat 4294967295)))) =
      .accept (.chunks 4294967295) ∧
    validate (.chunks (.primitive (.number (.ofNat 4294967296)))) = .reject .rangeError ∧
    validate (.windows (.primitive (.number .negZero)) .undef) = .reject .rangeError ∧
    validate (.windows (.primitive (.number .posInfinity)) .undef) = .reject .typeError ∧
    validate (.includes .undef (.primitive (.number (.ofNat 9007199254740991)))) =
      .accept (.search .undef (.finite 9007199254740991)) ∧
    validate (.includes .undef (.primitive (.number (.ofNat 9007199254740992)))) =
      .reject .rangeError := by decide +kernel

end JsProof.Objects.Iteration.Proposal
