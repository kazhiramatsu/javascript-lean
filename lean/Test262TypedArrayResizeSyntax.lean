import Test262TypedArrayResizeScan

/-! Complete scripts over a single fixed view on a resizable buffer.
Retain every requested size, argument, method and branch expectation.
The grammar permits independent choices at each of the three calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open TypedArrayFamily

abbrev lexAll := TypedArrayResizeScan.lexAll
abbrev Exception := TypedArrayDetach.ErrorName

inductive Op where
  | elementAt | copyWithin | entries | every | fill | filter | find | findIndex
  | findLast | findLastIndex | forEach | includes | indexOf | join | keys
  | lastIndexOf | map | reduce | reduceRight | reverse | slice | someMatch
  | sort | toLocaleString | values
  deriving Repr, DecidableEq, Lean.ToExpr

def Op.name : Op → String
  | .elementAt => "at"
  | .copyWithin => "copyWithin"
  | .entries => "entries"
  | .every => "every"
  | .fill => "fill"
  | .filter => "filter"
  | .find => "find"
  | .findIndex => "findIndex"
  | .findLast => "findLast"
  | .findLastIndex => "findLastIndex"
  | .forEach => "forEach"
  | .includes => "includes"
  | .indexOf => "indexOf"
  | .join => "join"
  | .keys => "keys"
  | .lastIndexOf => "lastIndexOf"
  | .map => "map"
  | .reduce => "reduce"
  | .reduceRight => "reduceRight"
  | .reverse => "reverse"
  | .slice => "slice"
  | .someMatch => "some"
  | .sort => "sort"
  | .toLocaleString => "toLocaleString"
  | .values => "values"

def Op.parse : String → Option Op
  | "at" => some .elementAt
  | "copyWithin" => some .copyWithin
  | "entries" => some .entries
  | "every" => some .every
  | "fill" => some .fill
  | "filter" => some .filter
  | "find" => some .find
  | "findIndex" => some .findIndex
  | "findLast" => some .findLast
  | "findLastIndex" => some .findLastIndex
  | "forEach" => some .forEach
  | "includes" => some .includes
  | "indexOf" => some .indexOf
  | "join" => some .join
  | "keys" => some .keys
  | "lastIndexOf" => some .lastIndexOf
  | "map" => some .map
  | "reduce" => some .reduce
  | "reduceRight" => some .reduceRight
  | "reverse" => some .reverse
  | "slice" => some .slice
  | "some" => some .someMatch
  | "sort" => some .sort
  | "toLocaleString" => some .toLocaleString
  | "values" => some .values
  | _ => none

theorem name_roundtrip (op : Op) : Op.parse op.name = some op := by cases op <;> rfl

inductive Answer where
  | empty | zero | bigZero
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Args where
  | empty | zero | bigZero | twoZeros | comma
  | callback (answer : Answer)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Call where
  op : Op
  args : Args
  deriving Repr, Lean.ToExpr, DecidableEq

def Call.supported (m : Call) : Bool :=
  match m.op,m.args with
  | .elementAt,.zero | .slice,.zero | .copyWithin,.twoZeros
  | .entries,.empty | .keys,.empty | .values,.empty | .sort,.empty
  | .reverse,.empty | .toLocaleString,.empty | .join,.zero | .join,.comma
  | .fill,.zero | .fill,.bigZero | .includes,.zero | .includes,.bigZero
  | .indexOf,.zero | .indexOf,.bigZero | .lastIndexOf,.zero | .lastIndexOf,.bigZero
  | .filter,.callback _ | .map,.callback _ | .forEach,.callback _
  | .reduce,.callback _ | .reduceRight,.callback _ | .someMatch,.callback _
  | .every,.callback _ | .find,.callback _ | .findLast,.callback _
  | .findIndex,.callback _ | .findLastIndex,.callback _ => true
  | _,_ => false

structure Setup where
  initial : Nat
  maximum : Nat
  offset : Nat
  count : Nat
  deriving Repr, Lean.ToExpr

structure Size where
  units : Nat
  subtract : Nat
  deriving Repr, Lean.ToExpr

structure Step where
  request : Size
  method : Call
  deriving Repr, Lean.ToExpr

structure Program where
  property : Op
  typeofMethod : Values.Text
  typeofResize : Values.Text
  family : Family
  setup : Setup
  first : Step
  second : Step
  last : Step
  resized : Exception
  caught : Exception
  deriving Repr, Lean.ToExpr

end JsProof.Test262.TypedArrayResize
