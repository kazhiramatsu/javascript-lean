import Test262TemporalDisplayUnitsSyntax

/-!
The first test uses the declared receiver and the second uses a new expression. The negative forEach closes over the original binding. Compare each computed ISO or duration rendering with the second column.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool} {row : Row} {table : Table} {rows : List Row} {p : Program}
variable {vs : List V} {val : V} {b : World S}

def invalid (receiver : String) (ts : Tokens) : Option (List Text) := do
  let (xs,t) ← TemporalOptions.Read.strings 11 (← take [.word "const",.word "notValid",
    .eq,.lb] ts)
  let t ← arrow (← take [.semi,.word "notValid",.dot,.word "forEach",.lp,.lp,
    .word "smallestUnit",.rp] t)
  let t ← arrow (← take [.lc,.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] t)
  let [] ← take [.word receiver,.dot,.word "toString",.lp,.lc,.word "smallestUnit",.rc,
    .rp,.comma,.word (TemporalInvalid.tag 1),.rp,.semi,.rc,.rp,.semi] t | none
  return xs

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← TemporalOptions.Read.binding ts
  let (one,t) ← Read.table (← take [.word "test",.lp,.word first.name] (← Read.declaration t))
  let (second,t) ← TemporalConstruct.construct (← take [.word "test",.lp] t)
  let (two,t) ← Read.table t
  return ⟨first.name,first.input,one,second,two,← invalid first.name t⟩

def Row.test (v : Payload) (row : Row) : Bool :=
  (compute v row.unit).any (fun result => decide (result = row.expected))

def Table.test (v : Payload) (table : Table) : Bool :=
  decide (0 < table.rows.length ∧ table.rows.length ≤ Arrays.maxLength) &&
    table.rows.all (Row.test v)

theorem Row.correct (ok : Row.test v row = true) :
    compute v row.unit = some row.expected ∧
    Query.test v (query "expectedResult" row.unit row.expected) = true := by
  unfold Row.test at ok
  cases found : compute v row.unit with
  | none => rw [found] at ok; cases ok
  | some expected =>
    rw [found] at ok
    have eq : expected = row.expected := of_decide_eq_true ok
    rw [← eq]
    exact ⟨rfl,answer _ found⟩

end JsProof.Test262.TemporalDisplayUnits
