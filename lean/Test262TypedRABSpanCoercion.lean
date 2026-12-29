import Test262IteratorSearchConversion
import ObjectTypedWindowPrepare

/-!
ECMA-262 2025 §§23.2.3.27 and 23.2.3.30. Source length is captured
before the first ToIntegerOrInfinity operation. The non-primitive at
either position has a single callable valueOf, which advances the
resize phase. A separately evaluated .length argument remains numeric.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

inductive Last where
  | omitted
  | number (x : Number)
  | length
  deriving Lean.ToExpr

inductive Side where
  | first (last : Last)
  | last (first : Number)
  deriving Lean.ToExpr

def Last.arg (n : Nat) : Last → V
  | .omitted => .undef
  | .number x => .primitive (.number x)
  | .length => .primitive (.number (.ofNat n))

def Last.cut (n : Nat) : Last → Nat
  | .omitted => n
  | .number x => relative n (truncate x)
  | .length => relative n (truncate (.ofNat n))

def request (m : Method) (n : Nat) : Side → Request
  | .first y => ⟨m,.object argument,y.arg n⟩
  | .last x => ⟨m,.primitive (.number x),.object argument⟩

def first (n : Nat) (a : Edit) : Side → Nat
  | .first _ => relative n (truncate a.value)
  | .last x => relative n (truncate x)

def finish (n : Nat) (a : Edit) : Side → Nat
  | .first y => y.cut n
  | .last _ => relative n (truncate a.value)

def cut (m : Method) (fixed : Option Nat) (n : Nat) (a : Edit) (p : Side) : Span :=
  ⟨first n a p,finish n a p,
    decide (m = .subarray ∧ fixed = none ∧ (request m n p).stop = .undef)⟩

def ops (a : Edit) : TypedArrays.Ranges.Ops State where
  check _ := none
  scalar _ _ := none
  number h v := do
    let (.normal (.primitive (.number x)),t) ←
      Conversion.Exotic.run a.methods Symbols.Constant.toPrimitive.id h (some .number) v | none
    return (.normal x,t)

def Converted (a : Edit) : Prop :=
  Conversion.Exotic.Converts a.methods Symbols.Constant.toPrimitive.id start (some .number)
    (.object argument) (.normal (.primitive (.number a.value)),update start)

theorem trigger (a : Edit) :
    (ops a).number start (.object argument) = some (.normal a.value,update start) := by
  rw [ops]
  dsimp only
  rw [Conversion.Exotic.run_iff.mpr (IteratorSearch.valueOf a)]
  rfl

theorem prepared {m : Method} {w : Witness} {n : Nat}
    (before : TypedArrays.Window.snapshot w m = some n) (a : Edit) (p : Side) :
    Prepared (ops a) w (request m n p) start
      (.normal (cut m w.view.fixed n a p),update start) := by
  have size : TypedArrays.Window.snapshot w (request m n p).method = some n := by
    cases p <;> exact before
  refine .convert size (TypedArrays.Window.converted_iff.mp ?_)
  cases p with
  | first y =>
    rw [TypedArrays.Window.convert, request]
    dsimp only
    rw [trigger]
    cases y <;> rfl
  | last _ => rfl
end JsProof.Test262.TypedRABSpan
