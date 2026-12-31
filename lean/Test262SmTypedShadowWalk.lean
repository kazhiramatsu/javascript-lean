import Test262SmTypedShadowTrace

/-!
An iterator with a valid fixed Int8 view measures the actual view length on every resume. The theorem is parametric in the result layout of the called realm. The visible done sequence and the original shadow descriptor are independent of the layout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

open TypedArrays.Iter (Trace Row Extends Delivered rows)
open Indexed (Layout Answer Cells viewNext)
open SmClassLoop (Advance)

structure Counter where
  size : Nat
  mask : Mask
  bound : Nat
  deriving Lean.ToExpr

def snap (n : Nat) (le : Bool) : Snapshot := ⟨view .int8 n,le,DataViews.zeros⟩
def cells (n : Nat) (le : Bool) := TypedIterCore.bytes (snap n le)
def values (n : Nat) := rows .value 0 (blank n)

theorem width (n : Nat) : (values n).length = n :=
  (count _ _ _).trans (SmTypedDense.size _)

theorem zero (n : Nat) (le : Bool) (i : Nat) :
    (snap n le).value i = .primitive (cell 0) := by
  rw [Snapshot.value,snap,SmTypedDense.zero_read]
  rfl

theorem walk (m : Mask) (foreign : Bool) (n : Nat) (small : n ≤ 4096)
    (p : Layout) (le : Bool) :
    ∃ t, Tested foreign p (view .int8 n) (cells n le) n 0
      (active m foreign) (values n) t := by
  have matchesCells : TypedArrays.Iter.Matches (cells n le) 0 (blank n) := by
    apply TypedIterCore.cells
    intro i d atI
    rw [SmTypedDense.found atI]
    exact zero _ _ _
  have size : (view .int8 n).length = some (0 + (blank n).length) := by
    rw [Nat.zero_add,SmTypedDense.size]
    exact (built _ small).available
  have limit : 0 + (blank n).length ≤ ArraySearch.limit := by
    rw [Nat.zero_add,SmTypedDense.size]
    exact Nat.le_trans small (by decide)
  obtain ⟨t,trace⟩ := TypedArrays.Iter.traversed (w:=active m foreign) (p:=p) (blank n)
    (next m foreign) rfl size limit matchesCells
  exact ⟨t,tested trace (Nat.le_trans small (by decide))
    ((Nat.zero_add (values n).length).trans (width _))⟩

structure Counted (foreign : Bool) (c : Counter) : Prop where
  size : c.size ≤ 4096
  installed : Ready c.mask foreign c.size
  ordinary : ∀ le, fetch (inspect c.size targetId) (snap c.size le) (after c.mask)
    slot target 1 = some (c.mask.out,after c.mask)
  ran : ∀ p le, ∃ t, Tested foreign p (view .int8 c.size) (cells c.size le)
    c.bound 0 (active c.mask foreign) (values c.size) t

theorem Counted.exact (ok : Counted foreign c) :
    c.size = c.bound := by
  obtain ⟨t,run⟩ := ok.ran ⟨0,11⟩ true
  have total := run.post.1
  rw [Nat.zero_add,width] at total
  exact total

theorem Counted.kept (ok : Counted foreign c) (p : Layout) (le : Bool) :
    ∃ t, Tested foreign p (view .int8 c.size) (cells c.size le)
      c.bound 0 (active c.mask foreign) (values c.size) t ∧
      t.cursor.source = none ∧ t.heap.node targetId = some (shadow c.mask) := by
  obtain ⟨t,run⟩ := ok.ran p le
  exact ⟨t,run,run.post.2.1,run.post.2.2 _ _ ok.installed.own⟩

def counter (c : Counter) := decide (c.size ≤ 4096 ∧ c.size = c.bound)

theorem counter_iff : counter c = true ↔ Counted foreign c := by
  rw [counter,decide_eq_true_eq]
  constructor
  · rintro ⟨small,equal⟩
    refine ⟨small,ready _ _ small,fun le => (defined _).read _ rfl _,?_⟩
    rw [← equal]; exact walk _ _ _ small
  · intro ok; exact ⟨ok.size,ok.exact⟩

end JsProof.Test262.SmTypedShadow
