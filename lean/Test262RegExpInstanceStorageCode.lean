import Test262RegExpInstanceStorageSyntax
import Test262RegExpInstanceStorageDescriptor
import Test262RegExpContextCall
import Test262RegExpOperand
import NumberOrder

/-! Fresh allocation records the original flags. The current literal,
not the property descriptor visible to the caller, selects the compiled
matcher and the built-in RegExpBuiltinExec semantics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

inductive Operand where
  | number (n : Nat)
  | object
  deriving Repr, Lean.ToExpr

def natValue (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))

structure Active where
  id : ObjectId
  code : RegExpContext.Literal
  deriving Repr, Lean.ToExpr

structure Frame where
  heap : World
  current : Option Active := none
  saved : Option ObjectId := none

def first : Frame := {heap := RegExpOperand.initial}

def Operand.resolve (f : Frame) : Operand → Option Objects.Value
  | .number n => some (natValue n)
  | .object => f.saved.map Objects.Value.object

def create (f : Frame) (src : Source) : Option Frame := do
  let code ← src.parse
  let (i,r) := StringFlags.create ⟨f.heap,{}⟩ code.flags
  return {f with current := some ⟨i,code⟩,heap := r.heap}

def Created (f : Frame) (src : Source) (g : Frame) :=
  ∃ input code i, src.pattern = some input ∧
    RegExpModifier.Decoded input code ∧ g.current = some ⟨i,code⟩ ∧
    (i,g.heap) = f.heap.allocate StringFlags.literal ∧
    f.heap.node i = none ∧ g.heap.node i = some StringFlags.literal ∧
    StringFlags.literal.own lastKey = some (data (natValue 0)) ∧ g.saved = f.saved

theorem created (ok : create f src = some g) : Created f src g := by
  obtain ⟨code,yes,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨input,pat,compiled⟩ := Assign.bind_some_iff.mp yes
  cases done
  have fresh := StringFlags.fresh ⟨f.heap,{}⟩ code.flags
  exact ⟨input,code,_,pat,RegExpModifier.decoded compiled,rfl,rfl,fresh.1,
    fresh.2.1,fresh.2.2.2.1,rfl⟩

theorem no_repeat (r : Number) (ok : r.lt (Number.ofNat 1) = true)
    (atLeast : 1 ≤ target) (safe : target ≤ 2^53) :
    r.gt (Number.ofNat target) = false := by
  have bound : (Number.ofNat 1).le (Number.ofNat target) = true := by
    rw [Number.natural_le (by decide) safe]
    exact decide_eq_true atLeast
  exact Number.lt_asymm (Number.lt_of_lt_of_le ok bound)

end JsProof.Test262.RegExpInstanceStorage
