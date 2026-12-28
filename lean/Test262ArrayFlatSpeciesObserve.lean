import Test262ArrayFlatSpeciesEngine

/-!
An ordinary result must have Array.prototype, fresh identity and the
expected sequence. A custom result is checked using OrdinaryHasInstance,
then its own length and the destructive property helper in source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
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
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

def Expected.check (i : Nat) (out : Reply) : Expected → Option Memory
  | .array items => do
    let (.normal (.object j),h) := out | none
    let (want,t) ← items.one false h
    guard (ArrayFlat.compare t (.object j) want)
    let o ← t.node j
    guard (decide (o.prototype = some arrayProto ∧ i ≠ j))
    guard (checkedField t arrayCtor protoKey (.object arrayProto))
    return t
  | .fails testError => do
    guard (ArrayFlat.agrees testError out.2 out.1)
    return out.2

def Expected.Holds (i : Nat) (out : Reply) (t : Memory) : Expected → Prop
  | .array items =>
    ∃ j h want o, out = (.normal (.object j),h) ∧ items.one false h = some (want,t) ∧
      ArrayFlat.EqualElements t (.object j) want ∧ t.node j = some o ∧
      o.prototype = some arrayProto ∧ i ≠ j ∧ Reads t arrayCtor protoKey (.object arrayProto)
  | .fails testError => ArrayFlat.Agrees testError out.2 out.1 ∧ t = out.2

theorem correct {i out t x} (ok : Expected.check i out x = some t) :
    x.Holds i out t := by
  cases x with
  | fails =>
    obtain ⟨_,test,done⟩ := unpack ok
    cases done
    exact ⟨ArrayFlat.caught (guarded test),rfl⟩
  | array =>
    obtain ⟨status,h⟩ := out
    cases status with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨⟨want,_⟩,made,ok⟩ := unpack ok
        obtain ⟨_,matchesArray,ok⟩ := unpack ok
        obtain ⟨o,node,ok⟩ := unpack ok
        obtain ⟨_,checks,ok⟩ := unpack ok
        obtain ⟨_,proto,ok⟩ := unpack ok
        cases ok
        obtain ⟨parent,fresh⟩ := of_decide_eq_true (guarded checks)
        exact ⟨j,h,want,o,rfl,made,ArrayFlat.compared (guarded matchesArray),node,
          parent,fresh,checked_get (guarded proto)⟩
      | _ => cases ok
    | _ => cases ok

abbrev Check := Text × Nat

def inspect (i : Nat) (h : Memory) : List Check → Option Memory
  | [] => some h
  | (name,n)::xs => do
    let t ← CopyScripts.verify h i name (num n) (IteratorBuild.trial n)
    inspect i t xs

inductive Inspected (i : Nat) : Memory → List Check → Memory → Prop where
  | nil : Inspected i h [] h
  | cons : CopyScripts.Probed IteratorCells.invoke h i (.string name) (num n)
             (IteratorBuild.trial n) t →
    Inspected i t xs z → Inspected i h ((name,n)::xs) z

theorem inspected {i h xs z} (ok : inspect i h xs = some z) : Inspected i h xs z := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨_,_⟩ := x
    obtain ⟨_,checked,ok⟩ := unpack ok
    exact .cons (CopyScripts.verify_sound _ checked) (ih ok)

def checkInstance (h : Memory) (i : Nat) : Option Unit := do
  let .object p ← Indexed.read h ctor protoKey | none
  guard (← Lineage.contains h i p)

theorem instance_ok {i h} (ok : checkInstance h i = some ()) :
    ∃ p, Reads h ctor protoKey (.object p) ∧ Objects.Reach h i p := by
  obtain ⟨ref,seen,ok⟩ := unpack ok
  cases ref with
  | object p =>
    obtain ⟨_,member,ok⟩ := unpack ok
    have same := guarded ok
    cases same
    exact ⟨p,Indexed.get_data seen _,(Lineage.contains_iff member).mp rfl⟩
  | _ => cases ok

def Custom.check (p : Custom) (out : Reply) : Option Memory := do
  match p.checks with
  | none =>
    guard (ArrayFlat.agrees true out.2 out.1)
    guard (counters p out.2)
    return out.2
  | some (has,xs) =>
    let (.normal (.object i),h) := out | none
    checkInstance h i
    guard (counters p h)
    let o ← h.node i
    guard (decide ((o.own lengthKey).isSome = has))
    inspect i h xs

def Custom.Holds (p : Custom) (out : Reply) (t : Memory) :=
  counters p out.2 = true ∧ match p.checks with
  | none => ArrayFlat.Agrees true out.2 out.1 ∧ t = out.2
  | some (has,xs) => ∃ i h o proto, out = (.normal (.object i),h) ∧
      Reads h ctor protoKey (.object proto) ∧ Objects.Reach h i proto ∧
      h.node i = some o ∧ (o.own lengthKey).isSome = has ∧ Inspected i h xs t

theorem custom_checked {p : Custom} {out t} (ok : p.check out = some t) :
    p.Holds out t := by
  unfold Custom.Holds
  rw [Custom.check] at ok
  cases checks : p.checks with
  | none =>
    rw [checks] at ok
    obtain ⟨_,caught,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    exact ⟨guarded eq,ArrayFlat.caught (guarded caught),rfl⟩
  | some pair =>
    obtain ⟨has,xs⟩ := pair
    rw [checks] at ok
    obtain ⟨status,h⟩ := out
    cases status with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨⟨⟩,instanceOf,ok⟩ := unpack ok
        obtain ⟨_,count,ok⟩ := unpack ok
        obtain ⟨o,node,ok⟩ := unpack ok
        obtain ⟨_,length,ok⟩ := unpack ok
        obtain ⟨proto,read,reach⟩ := instance_ok instanceOf
        exact ⟨guarded count,i,h,o,proto,rfl,read,reach,node,
          of_decide_eq_true (guarded length),inspected ok⟩
      | _ => cases ok
    | _ => cases ok
end JsProof.Test262.ArrayFlatSpecies
