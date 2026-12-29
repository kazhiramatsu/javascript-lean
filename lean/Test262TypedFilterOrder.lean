import Test262TypedFilterOrderGetter
import Test262TypedAnswerRead

/-!
Binding strict and sloppy scripts to the getter, original expressions, both assertions, and the all-callbacks-before-species derivation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)



open TypedArrays.Callback.Count (Job Counter)
open TypedCallbackCount (source)
open TypedSpecies (resultId)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  symbol : Bool
  n : Nat
  expected : Nat
  answer : Bool
  deriving Repr, Lean.ToExpr

namespace Read
open TypedCallback.Read (nat increment)
open TypedAnswer.Read (ctor block endAll)

def init : Parts := [.semi] ++ binding "sample" ++ ctor ++ [.word "length",.rp,.rp,.semi] ++
  binding "calls" ++ [.decimal 0,.semi] ++ binding "before" ++ [.word "false",.semi,
  .word "sample",.dot,.word "constructor",.eq,.lc,.rc,.semi,
  .word "Object",.dot,.word "defineProperty",.lp,.word "sample"]

def site : Reader Bool := fun t => do
  if let some t := take [.comma,.str (ascii "constructor")] t then return (false,t)
  return (true,← take [.dot,.word "constructor",.comma,.word "Symbol",.dot,.word "species"] t)

def getter : Parts := [.comma,.lc,.word "get",.colon] ++ block ++
  [.word "before",.eq,.word "calls"]
def invoke : Parts := [.word "length",.semi,.rc] ++ endAll ++
  [.word "sample",.dot,.word "filter",.lp] ++ block
end Read

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← family ts
  let (n,t) ← TypedCallback.Read.nat (← take (binding "length") t)
  let (site,t) ← Read.site (← take Read.init t)
  let ⟨.equal true false,_,_⟩::t ← take Read.getter t | none
  let t ← TypedCallback.Read.increment "calls" (← take Read.invoke t)
  let (a,t) ← TypedCallback.Read.nat (← take (TypedAnswer.Read.endAll ++ TypedCallback.Read.same ++
    [.word "calls",.comma]) t)
  let (.flag b,t) ← datum (← take (TypedCallback.Read.same ++ [.word "before",.comma]) (← finish t)) | none
  let [] ← take TypedAnswer.Read.endAll (← finish t) | none
  return ⟨f,site,n,a,b⟩

def verify (p : Program) :=
  (source p.family 1).check &&
    decide (p.n ≤ 4096 ∧ p.expected = p.n ∧ p.answer = true)

def Program.last (p : Program) :=
  (finishAt p.family p.n 0 p.n).heap.extra.calls

structure Completed (p : Program) (k : Element) (f : Factory) (le : Bool) : Prop where
  assigned : TypedSpecies.Changed TypedSpecies.initial box boxed
  installed : TypedSpecies.Changed boxed (edit p.symbol) (placed p.symbol)
  collectedAll : Collected p.family p.n k f le
  allocated : let w := original ((source p.family p.n).record k f)
    TypedArrays.Species.Produced (allocate p.n w.view.element) w (.size 0)
      (entered p.symbol p.last) (.normal (TypedSpeciesDefault.fresh w.view.element 0),
        returned p.symbol p.last p.n)
  count : p.last = p.expected
  before : (returned p.symbol p.last p.n).extra.before = p.answer
  earlier : ∀ i, i < p.n → (returned p.symbol i p.n).extra.before = false

def Passed (p : Program) :=
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun k => Completed p k f le) (p.family.elements half)) flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨one,short,count,answer⟩ := ok
  have small : p.n ≤ 2^53 := Nat.le_trans short (by decide)
  intro flags off half le
  apply every
  intro f member
  apply TypedArrayFamily.visits_iff.mpr
  intro k hit
  obtain ⟨setup1,setup2⟩ := setup p.symbol
  refine ⟨setup1,setup2,collected one short hit off member le,produced _ _ _ _,count.symm,
    ?_,fun _ inside => premature _ inside small⟩
  rw [answer]
  exact (recognized small small).mpr rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedFilterOrder
