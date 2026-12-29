import Test262ArraySortPairCompare
import Test262ArraySortPairDefault

/-!
The noStrict profile verifies the directive-bearing callback under
all schedules. The conversion diagnostic requires at least one
SortCompare call. Separate slots prevent a query from changing the
array whose stable writeback is proved by ArraySort.Executes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortPair
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId variableSlot)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort (Keyer SortKey)
open ArraySortHooks (Reads)

def Program.enough (p : Program) := match p with
  | .numeric .. => checked p
  | .calls _ b => decide (b ≤ 2)

def Program.Trace (p : Program) := match p with
  | .numeric .. => AllNumeric p
  | .calls s b => AllCalls s b

def verify (calls : Bool) (p : Program) :=
  decide (p.usesDefault = calls) && p.enough && p.written.isSome

structure Passed (calls : Bool) (p : Program) : Prop where
  profile : p.usesDefault = calls
  before : p.Before
  comparisons : p.Trace
  finish : ∃ u, p.After u ∧ ArraySort.Executes p.ops p.start p.request (.normal (.object source),u) 2

theorem sound {calls} {p : Program} (ok : verify calls p = true) : Passed calls p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨tag,ready⟩,done⟩ := ok
  refine ⟨of_decide_eq_true tag,p.before,?_,?_⟩
  · cases p with
    | numeric x y => exact binding ready
    | calls s b => exact observed (of_decide_eq_true ready)
  · cases h : p.written with
    | none => rw [h] at done;cases done
    | some u => exact ⟨u,Program.after h,Program.executed (Program.after h)⟩

def Pass (calls strict : Bool) (effective : String) : Prop :=
  (calls = true ∨ strict = false) ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed calls p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : verify true p = true) (strict : Bool) : Pass true strict (script strict src) :=
  ⟨.inl rfl,ts,p,lexedWith lexAll bind comment lex strict,read,sound ok⟩

theorem passOne {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : verify false p = true) : Pass false false (script false src) :=
  ⟨.inr rfl,ts,p,lexedWith lexAll bind comment lex false,read,sound ok⟩

end JsProof.Test262.ArraySortPair
