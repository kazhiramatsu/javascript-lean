import Test262AtomicWaitGate
import Test262AtomicCell
import Test262NumericText

/-!
Finite callback syntax for DoWait. Inherited valueOf is tried before an own toString.
Only Symbol.toPrimitive is passed the number hint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

/-- Literal results admitted in the callback bodies. -/
inductive Atom where
  | noneGiven | null | off | zero | negative | stringZero
  deriving Lean.ToExpr, DecidableEq, Repr

def Atom.num : Atom → Option Number
  | .noneGiven => some .nan
  | .null | .off => some .posZero
  | .zero => some (.ofNat 0)
  | .negative => some (.ofInt (-1))
  | .stringZero => NumericText.toNumber (ascii "0")

inductive Receiver where
  | valueOf | toString | toPrimitive
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Method where
  | baseValueOf | ownValueOf | ownToString | exotic
  deriving Lean.ToExpr, DecidableEq, Repr

structure Dispatch where
  receiver : Receiver
  method : Method
  args : List Text
  /-- No primitive means inherited Object.prototype.valueOf returned the object. -/
  answer : Option Atom
  deriving Lean.ToExpr, DecidableEq, Repr

structure Context where
  valueOf : Option Atom := none
  toString : Option Atom := none
  toPrimitive : Option Atom := none
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Timeout where
  | omitted
  | literal (x : Atom)
  | reference (x : Receiver)
  deriving Lean.ToExpr, DecidableEq, Repr

def invoked (ctx : Context) : Timeout → Option (List Dispatch × Atom)
  | .omitted => some ([],.noneGiven)
  | .literal x => some ([],x)
  | .reference .valueOf => do
    let x ← ctx.valueOf
    pure ([⟨.valueOf,.ownValueOf,[],some x⟩],x)
  | .reference .toString => do
    let x ← ctx.toString
    pure ([⟨.toString,.baseValueOf,[],none⟩,⟨.toString,.ownToString,[],some x⟩],x)
  | .reference .toPrimitive => do
    let x ← ctx.toPrimitive
    pure ([⟨.toPrimitive,.exotic,[ascii "number"],some x⟩],x)

inductive Delay where
  | infinity | zero | positive (value : Number)
  deriving DecidableEq, Repr

def clamp (x : Number) : Delay :=
  if x = .nan ∨ x = .posInfinity then .infinity
  else if x.isZero || x.lt .posZero then .zero
  else .positive x

def coerce (ctx : Context) (t : Timeout) : Option (List Dispatch × Delay) := do
  let (log,x) ← invoked ctx t
  let n ← x.num
  pure (log,clamp n)

theorem coerce_iff : coerce ctx t = some (log,d) ↔
    ∃ x n, invoked ctx t = some (log,x) ∧ x.num = some n ∧ clamp n = d := by
  constructor
  · intro ok
    obtain ⟨⟨l,x⟩,a,b⟩ := unpack ok
    obtain ⟨n,e,c⟩ := unpack b
    cases c
    exact ⟨x,n,a,e,rfl⟩
  · rintro ⟨x,n,a,b,rfl⟩
    exact repack a (repack b rfl)

theorem omitted (ctx : Context) : coerce ctx .omitted = some ([],.infinity) := by rfl

theorem null_or_false (ctx : Context) :
    coerce ctx (.literal .null) = some ([],.zero) ∧
    coerce ctx (.literal .off) = some ([],.zero) := ⟨rfl,rfl⟩

theorem negative (ctx : Context) : coerce ctx (.literal .negative) = some ([],.zero) := by rfl

theorem fallback (present : ctx.toString = some .stringZero) :
    coerce ctx (.reference .toString) = some
      ([⟨.toString,.baseValueOf,[],none⟩,⟨.toString,.ownToString,[],some .stringZero⟩],.zero) := by
  rw [coerce,invoked,present]
  rfl

theorem exotic (present : ctx.toPrimitive = some x) (numeric : x.num = some n) :
    coerce ctx (.reference .toPrimitive) =
      some ([⟨.toPrimitive,.exotic,[ascii "number"],some x⟩],clamp n) := by
  apply coerce_iff.mpr
  exact ⟨x,n,by rw [invoked,present]; rfl,numeric,rfl⟩

end JsProof.Test262.AtomicImmediate
