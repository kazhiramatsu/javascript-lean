import Test262ArrayFlatCall

/-!
CompareArray observes exact length and SameValue at each index. Each read in
this profile is an ordinary data read. Object equality uses references, even
when two nested arrays have identical contents.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

def compare (t : Memory) : V → V → Bool
  | .object i,.object j =>
    match Indexed.size t i with
    | some n => checkedField t i lengthKey (num n) &&
      checkedField t j lengthKey (num n) && IteratorCells.loop t i j i
    | none => false
  | _,_ => false

def Reads (t : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Get IteratorCells.invoke t i k (.object i) t.nodes.length (.normal v,t)

def EqualElements (t : Memory) (x y : V) :=
  ∃ i j n, x = .object i ∧ y = .object j ∧
    Reads t i lengthKey (num n) ∧ Reads t j lengthKey (num n) ∧
    ∀ k, k < n → ∃ v, Reads t i (indexKey k) v ∧ Reads t j (indexKey k) v

theorem compared {t x y} (ok : compare t x y = true) : EqualElements t x y := by
  cases x <;> cases y <;> try cases ok
  next i j =>
    rw [compare] at ok
    cases size : Indexed.size t i with
    | none => rw [size] at ok;cases ok
    | some n =>
      rw [size] at ok
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.and_eq_true] at ok
      obtain ⟨⟨len,other⟩,loop⟩ := ok
      obtain ⟨m,hit,_,eq⟩ := IteratorCells.comparisons loop
      rw [size] at hit
      cases hit
      exact ⟨i,j,n,rfl,rfl,checked_get len,checked_get other,fun k lt =>
        IteratorCells.matched (eq k lt) _⟩

def test (elements : Bool) (a s : Bool) (h : Memory) (x y : Expr) : Option Memory := do
  let (v,u) ← x.eval a s h
  let (w,t) ← y.eval a s u
  guard (if elements then compare t v w else decide (v = w))
  return t

def Tested (elements : Bool) (a s : Bool) (h : Memory) (x y : Expr) (t : Memory) :=
  ∃ v u w, x.Evaluated a s h v u ∧ y.Evaluated a s u w t ∧
    if elements then EqualElements t v w else v = w

theorem checked {e a s h x y t} (ok : test e a s h x y = some t) :
    Tested e a s h x y t := by
  obtain ⟨⟨v,u⟩,left,ok⟩ := unpack ok
  obtain ⟨⟨w,_⟩,right,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  cases ok
  refine ⟨v,u,w,evaluated left,evaluated right,?_⟩
  cases e with
  | true => exact compared (guarded eq)
  | false => exact of_decide_eq_true (p := v = w) (guarded eq)

def checkMethod (h : Memory) (m : Bool) (want : Text) :=
  checkedField h arrayCtor (key "prototype") (.object arrayProto) &&
  checkedField h arrayProto (key (textOf m)) (.object (fn m)) &&
  callable h (.object (fn m)) && decide (want = ascii "function")

def HasMethod (h : Memory) (m : Bool) (want : Text) :=
  Reads h arrayCtor (key "prototype") (.object arrayProto) ∧
  Reads h arrayProto (key (textOf m)) (.object (fn m)) ∧
  callable h (.object (fn m)) = true ∧ want = ascii "function"

theorem available {h m want} (ok : checkMethod h m want = true) : HasMethod h m want := by
  rw [checkMethod,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  exact ⟨checked_get a,checked_get b,c,of_decide_eq_true d⟩

def agrees (testError : Bool) (t : Memory) : Objects.Completion V → Bool
  | .typeError => !testError
  | .throwValue e => testError && freshError t e ArrayCopy.testProto
  | .normal _ => false

def Agrees (testError : Bool) (t : Memory) : Objects.Completion V → Prop
  | .typeError => testError = false
  | .throwValue e => testError = true ∧ freshError t e ArrayCopy.testProto = true
  | .normal _ => False

theorem caught {testError t c} (ok : agrees testError t c = true) :
    Agrees testError t c := by
  cases c with
  | typeError => cases testError <;> cases ok;rfl
  | throwValue => exact Bool.and_eq_true_iff.mp ok
  | normal => cases ok
end JsProof.Test262.ArrayFlat
