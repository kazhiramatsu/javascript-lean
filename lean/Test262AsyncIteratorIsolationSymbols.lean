import Test262AsyncIteratorIsolationSyntax
import Test262SymbolJournal

/-!
A global named Symbol can be assigned a new object while every
well-known symbol keeps its identity. Both locally allocated keys
remain fresh even when their descriptions coincide.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

def first (prior : Symbols.Pool) := Symbols.next prior
def second (prior : Symbols.Pool) (x : Text) :=
  Symbols.next (Symbols.replay prior [.create (some x)])

theorem privateSymbols {prior : Symbols.Pool} (older : Symbols.Earlier prior) (x y : Text) :
    let hist := Symbols.replay prior [.create (some y),.create (some x)]
    Symbols.find (.localId 0 (some x)) hist = some (first prior) ∧
      Symbols.find (.localId 1 (some y)) hist = some (second prior x) ∧
      first prior ≠ second prior x ∧
      ∀ c : Symbols.Constant, c.id ≠ first prior ∧ c.id ≠ second prior x := by
  let singleton : Symbols.Journal := [.create (some x)]
  have one := (Symbols.creates_fresh older [] (some x)).1
  obtain ⟨two,apart⟩ := Symbols.creates_fresh older singleton (some y)
  have same := Symbols.stable (.localId 1 (some y)) one
  have held : Symbols.find (.localId 0 (some x))
      (Symbols.replay prior [.create (some y),.create (some x)]) = some (first prior) := same
  refine ⟨held,two,apart _ _ one,?_⟩
  intro c
  exact ⟨Symbols.fresh_distinct c _ (Symbols.limits one).1,
    Symbols.fresh_distinct c _ (Symbols.limits two).1⟩

def original : Object :=
  (plain.put (key "iterator") (.data (.symbol Symbols.Constant.iterator.id) false false false)).put
    (key "asyncIterator") (.data (.symbol Symbols.Constant.asyncIterator.id) false false false)

def replacement (x : Text) : Object :=
  (plain.put (key "iterator") (.fresh (.symbol (first [])))).put
    (key "asyncIterator") (.fresh (.symbol (second [] x)))

def symbolKey := key "Symbol"
def valuesKey := key "values"
def globalObject := plain.put symbolKey (.data (.object control) true false true)

def realm (x : Text) : Memory :=
  let empty := Arrays.build (some arrayProto) 0 []
  let proto := IteratorCells.arrayPrototype.put valuesKey (.data (.object arrayIter) true false true)
  let h := IteratorCells.realm empty original (replacement x) globalObject plain {}
  h.setNode arrayProto proto

def fieldObject (n : Nat) (xs : List (Nat × Nat)) : Object :=
  IteratorCells.sized n (xs.map fun x => (x.1,.number (.ofNat x.2)))

def Site.input (site : Site) (o : Object) : Object :=
  match site with
  | .symbols x _ =>
    (o.put (.symbol (first [])) (.fresh (.object throwFn))).put
      (.symbol (second [] x)) (.fresh (.object repeated))
  | .next => o

theorem intrinsic_untouched (x y : Text) (o : Object) (c : Symbols.Constant) :
    ((Site.symbols x y).input o).own (.symbol c.id) = o.own (.symbol c.id) := by
  obtain ⟨_,_,_,distinct⟩ := privateSymbols Symbols.empty_earlier x y
  obtain ⟨a,b⟩ := distinct c
  unfold Site.input
  rw [Object.own_put_other _ (fun e => b (Key.symbol.inj e)),
    Object.own_put_other _ (fun e => a (Key.symbol.inj e))]
end JsProof.Test262.AsyncIteratorIsolation
