import Test262IteratorSearchProbe

/-!
An exact first match or a full miss on the captured window.
Both the call and the search rules are included. The heap left by
the scan is exactly the heap after the fromIndex conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def Case.run (c : Case) (big last : Bool) :=
  ArraySearch.run (c.ops big) start (c.request big last) 8

def Case.test (c : Case) (big last : Bool) : Bool :=
  match c.run big last with
  | none => false
  | some z =>
    let a := c.assertion last
    decide (z.result.map (ArraySearch.answer a.method) = .normal (.primitive a.expected))

def Case.both (c : Case) (big : Bool) := c.test big false && c.test big true
def Case.check (c : Case) := c.ready && c.both false && c.both true

structure Searched (c : Case) (e : Element) (le last : Bool) (b : Block)
    (z : Trail State) : Prop where
  execution : Searches (c.ops (format e).big) start (c.request (format e).big last) z
  traversal : Visits (c.selection (format e).big last) (entry last) 0 z
  stable : ArraySearch.Snapshot (c.selection (format e).big last) (entry last) (observe c e le last b)
  keys : z.keys = ArraySearch.schedule (c.window last) 0 z.keys.length
  heap : z.heap = entry last
  result : z.result.map (ArraySearch.answer (c.assertion last).method) =
    .normal (.primitive (c.assertion last).expected)

variable {c : Case} {e : Element} {le last : Bool} {b : Block} {z : Trail State}

theorem Searched.hit (steps : Searched c e le last b z) {k : Nat}
    (hit : z.result = .normal (some k)) :
    ∃ j v, ArraySearch.Prefix (c.selection (format e).big last) (entry last) 0 (entry last) j ∧
      j < (c.window last).count ∧ k = (c.window last).index j ∧ k < c.size ∧
      observe c e le last b k = some v ∧
      ArraySearch.equal (c.assertion last).method v (c.request (format e).big last).needle = true := by
  obtain ⟨_,_,prior,active,idx,len,val,eq⟩ := steps.traversal.snapshot_hit steps.stable hit
  rw [captured] at len
  exact ⟨_,_,prior,active,idx,len,val,eq⟩

theorem Searched.miss (steps : Searched c e le last b z) (miss : z.result = .normal none) :
    ArraySearch.Prefix (c.selection (format e).big last) (entry last) 0
      (entry last) (c.window last).count := steps.traversal.snapshot_miss steps.stable miss

theorem tested (ok : c.check = true) (big last : Bool) :
    Ready c ∧ c.test big last = true := by
  rw [Case.check,Case.both,Case.both,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨(ready_iff c).mp ok.1.1,?_⟩
  cases big with
  | false => cases last <;> first | exact ok.1.2.1 | exact ok.1.2.2
  | true => cases last <;> first | exact ok.2.1 | exact ok.2.2

theorem searched (ok : c.check = true)
    (image : Image e le (c.plan.atState (entry last).extra) b) :
    ∃ z, Searched c e le last b z := by
  obtain ⟨valid,result⟩ := tested ok (format e).big last
  rw [Case.test] at result
  cases ran : c.run (format e).big last with
  | none => rw [ran] at result;cases result
  | some z =>
    rw [ran] at result
    have execution := (ArraySearch.run_iff.mp ran).1
    have steps : Visits (c.selection (format e).big last) (entry last) 0 z := by
      cases execution with
      | typeError setup | thrown setup => rw [prepared valid] at setup;cases setup
      | ready setup scan => rw [prepared valid] at setup;cases setup;exact scan
    have stable := snapshot (last:=last) valid image
    exact ⟨z,execution,steps,stable,steps.schedule,steps.unchanged stable,of_decide_eq_true result⟩
end JsProof.Test262.IteratorSearch
