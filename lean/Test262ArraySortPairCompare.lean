import Test262ArraySortPairRealm
import Test262CompoundNumbers

/-!
The strict comparator sees the supplied undefined rather than the
top-level global. The arithmetic result is checked against the key
order in both directions, including ties and repeated-index calls.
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
open Compound.ArithmeticNumber (sum)
set_option exponentiation.threshold 4096

def arithmetic : V → V → Option Number
  | .primitive (.number x),.primitive (.number y) => sum x y.negate
  | _,_ => none

def agrees (p : Program) (x y : V) : Bool :=
  match p.keyer x,p.keyer y,arithmetic x y with
  | some a,some b,some r =>
    decide (r.le (.ofNat 0) = ArraySort.le a b ∧ r.ge (.ofNat 0) = ArraySort.le b a)
  | _,_,_ => false

def Agreement (p : Program) (x y : V) :=
  ∃ a b r, p.keyer x = some a ∧ p.keyer y = some b ∧ arithmetic x y = some r ∧
    r.le (.ofNat 0) = ArraySort.le a b ∧ r.ge (.ofNat 0) = ArraySort.le b a

theorem agreement {p : Program} {x y : V} (h : agrees p x y = true) : Agreement p x y := by
  rw [agrees] at h
  cases a : p.keyer x with
  | none => rw [a] at h;cases h
  | some k =>
    rw [a] at h
    cases b : p.keyer y with
    | none => rw [b] at h;cases h
    | some j =>
      rw [b] at h
      cases r : arithmetic x y with
      | none => rw [r] at h;cases h
      | some n =>
        rw [r] at h
        exact ⟨k,j,n,a,b,r,of_decide_eq_true h⟩

def checked (p : Program) := p.items.all fun x => p.items.all (agrees p x)

structure Numeric (p : Program) (q : Query) : Prop where
  supplied : (issue q).receiver = .undef ∧ (issue q).args = [q.1,q.2]
  actual : ArrayCallback.BindsThis IteratorCells.box global p.start true (issue q).receiver .undef p.start
  top : Reads p.start global (key "global") (.object global)
  builtIn : Reads p.start global (key "undefined") .undef
  avoidsFirst : GeneratorMeta.strict .undef (.object global) = false
  avoidsSecond : GeneratorMeta.strict .undef .undef = true
  returned : Agreement p q.1 q.2

def AllNumeric (p : Program) :=
  ∀ qs, Allowed p.items qs → ∀ q ∈ qs, Numeric p q

theorem binding {x y : Nat} (ok : checked (.numeric x y) = true) :
    AllNumeric (.numeric x y) := by
  intro qs valid q belongs
  obtain ⟨first,last⟩ := valid _ belongs
  rw [checked,Values.checked_all] at ok
  have row := ok _ first
  rw [Values.checked_all] at row
  exact ⟨⟨rfl,rfl⟩,.exactValue,checked_get rfl,checked_get rfl,rfl,rfl,agreement (row _ last)⟩

theorem sloppy_would_fail {x y : Nat} (q : Query) :
    let h := (Program.numeric x y).start
    ArrayCallback.BindsThis IteratorCells.box global h false (issue q).receiver (.object global) h ∧
    Reads h global (key "global") (.object global) ∧
    GeneratorMeta.strict (.object global) (.object global) = true :=
  ⟨.undef,checked_get rfl,rfl⟩

end JsProof.Test262.ArraySortPair
