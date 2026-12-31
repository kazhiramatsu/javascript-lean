import Test262RegExpBufferMethods
import Test262DenseLoop

/-! Immutable bindings for one assertion. Only a bound identifier may
be referenced. Message construction is part of evaluation and cannot
hide getters, conversions, or references to missing variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)


structure Env where
  line : Option Text := none
  desc : Option Text := none
  expected : Option Bool := none
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Word where
  | str (value : Text)
  | line
  | desc
  | choose (yes no : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Words := List Word

def Word.read (e : Env) : Word → Option Text
  | .str s => some s
  | .line => e.line
  | .desc => e.desc
  | .choose yes no => e.expected.map fun b => if b then yes else no

def join (e : Env) : Words → Option Text
  | [] => some []
  | x :: xs => do
    let s := (← x.read e) ++ (← join e xs)
    if s.length ≤ 9007199254740991 then some s else none

inductive Assembled (e : Env) : Words → Text → Prop where
  | stop : Assembled e [] []
  | more : x.read e = some a → Assembled e xs b →
      (a ++ b).length ≤ 9007199254740991 → Assembled e (x :: xs) (a ++ b)

theorem assembled {e xs s} (ok : join e xs = some s) : Assembled e xs s := by
  induction xs generalizing s with
  | nil => cases ok;exact .stop
  | cons x xs ih =>
    rw [join] at ok
    obtain ⟨a,head,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,tail,last⟩ := Assign.bind_some_iff.mp rest
    dsimp only at last
    split at last
    next size => cases last;exact .more head (ih tail) size
    next => cases last

inductive Want where
  | found (truth : Bool)
  | expected
  | text (value : Text)
  | unit
  | index (offset : Nat) (plusLength : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Want.read (e : Env) : Want → Option Observation
  | .found b => some (.found b)
  | .expected => e.expected.map .found
  | .text s => some (.first s)
  | .unit => do
    let x :: _ ← e.line | none
    return .first [x]
  | .index i add => do
    let k ← if add then e.line.map List.length else some 0
    if i + k ≤ 2^53 then some (.atIndex (i+k)) else none

theorem exact_add {e : Env} {i v}
    (ok : Want.read e (.index i true) = some v) :
    ∃ s, e.line = some s ∧ v = .atIndex (i+s.length) ∧
      Compound.ArithmeticNumber.run (.ofNat i) (.ofNat s.length) .add =
        some (.ofNat (i+s.length)) := by
  unfold Want.read at ok
  cases bound : e.line with
  | none => rw [bound] at ok;cases ok
  | some s =>
    rw [bound] at ok
    change (if i + s.length ≤ 2^53 then some (.atIndex (i+s.length)) else none) = some v at ok
    split at ok
    next sum => cases ok;exact ⟨s,rfl,rfl,UriBits.add sum⟩
    next => cases ok

end JsProof.Test262.RegExpBufferTable
