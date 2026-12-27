import Test262ClassInit
import Test262Compound

/-!
Closed source for a default constructor with one private assignment
method. A setter either saves its argument in a second private field
or updates a public flag. The forbidden RHS is an explicit throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)
abbrev HeapState := Classes.Store

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Member where
  | data (old : Datum)
  | capture (old : Datum)
  | signal (old : Datum)
  | getter (old : Datum)
  | method
  deriving Repr, Lean.ToExpr

def Member.label : Member → String
  | .method => "privateMethod"
  | _ => "field"

inductive Argument where
  | literal (d : Datum)
  | forbidden (message : Text)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | throws
  | value (v : Datum)
  | stored (v saved : Datum)
  | noSetter (v : Datum)
  | identity
  deriving Repr, Lean.ToExpr

structure Program where
  member : Member
  op : Operator
  arg : Argument
  expect : Expect
  deriving Repr, Lean.ToExpr
end JsProof.Test262.CompoundPrivate
