import Test262AtomicViews
import Test262TryIntegerFloor
import Test262StringInteger
import Test262RegExpOperand

/-!
Array expression evaluation and the re-entrant numeric conversion boundary. The admitted callback returns an integer literal without altering the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

inductive Expr where
  | literal (x : Scalar)
  | text (s : Text)
  | fromText (s : Text)
  | object (x : Scalar)
  | missing
  | pi
  deriving Lean.ToExpr, Repr

/-- A projected object contains precisely the literal's own valueOf method.
Object 1 names the current literal. Each loop iteration uses a fresh projection
because no source expression compares or stores the reference anywhere else. -/
structure Item where
  hook : Bool
  output : Datum

def datum : Scalar → Datum
  | .number z => .number (.ofInt z)
  | .big z => .big z
  | .negativeZero => .number .negZero

theorem primitive (z : Scalar) : z.value = .primitive (datum z) := by cases z <;> rfl

def Expr.eval : Expr → Option Item
  | .literal x => some ⟨false,datum x⟩
  | .text s => some ⟨false,.text s⟩
  | .fromText s => do pure ⟨false,.big (← BigIntText.parse s)⟩
  | .object x => some ⟨true,datum x⟩
  | .missing => some ⟨false,.undef⟩
  | .pi => some ⟨false,RegExpOperand.pi⟩

theorem parsed_bigint :
    (Expr.fromText s).eval = some ⟨false,.big z⟩ ↔ BigIntText.Literal s z := by
  rw [← BigIntText.parse_iff]
  constructor
  · intro ok
    obtain ⟨_,read,done⟩ := unpack ok
    cases done
    exact read
  · intro ok
    exact repack ok rfl

theorem pi_intrinsic :
    RegExpMatch.Resolved RegExpOperand.initial (RegExpOperand.math "PI" RegExpOperand.pi) ∧
    Expr.pi.eval = some ⟨false,.number (.ofBits 0x400921fb54442d18)⟩ :=
  ⟨RegExpOperand.builtins.2.1,rfl⟩

open AtomicNotify (Event Store inspect symbol)

def objectOps (v : Datum) : Objects.Conversion.Operations (List Event) :=
  {AtomicViews.ops with
    call := fun h target receiver args => do
      guard (target = .object 4 ∧ receiver = .object 1 ∧ args = [])
      let k := {h with extra := h.extra ++ [.call receiver args]}
      pure (.normal (.primitive v),k)}

def materialize (v : Datum) (events : List Event) : Option (Datum × Store) := do
  let h := {AtomicViews.realm .callFirst with extra := events}
  let (.normal (.primitive .undef),k) ← inspect h 1 symbol | none
  let (.normal (.primitive result),l) ←
    Objects.Conversion.ordinary (objectOps v) k 1 .number | none
  pure (result,l)

def called (log : List Event) :=
  ((log ++ [.exotic]) ++ [.valueOf]) ++ [.call (.object 1) []]

theorem valueOf (v : Datum) (log : List Event) :
    materialize v log =
    some (v,{AtomicViews.realm .callFirst with extra := called log}) := by rfl

def Item.convert (x : Item) (log : List Event) : Option (Datum × List Event) :=
  if x.hook then do
    let (v,h) ← materialize x.output log
    pure (v,h.extra)
  else some (x.output,log)

def Item.events (x : Item) (log : List Event) :=
  if x.hook then called log else log

theorem Item.converts (x : Item) (log : List Event) :
    x.convert log = some (x.output,x.events log) := by
  rw [convert,events]
  split
  · exact repack (valueOf x.output log) rfl
  · rfl

theorem object_calls (z : Scalar) (log : List Event) :
    let x : Item := ⟨true,datum z⟩
    x.convert log = some (datum z,called log) ∧
    x.convert (called log) = some (datum z,called (called log)) ∧
    x.convert (called (called log)) = some (datum z,called (called (called log))) := by
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AtomicStoreViews
