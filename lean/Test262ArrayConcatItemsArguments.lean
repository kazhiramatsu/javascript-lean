import Test262ArrayConcatItemsRealm

/-!
The visible argument fields initially agree with their actual values.
An accessor replacement or successful deletion of an index severs a
live parameter link. All other slots, including after a length change
or @@isConcatSpreadable assignment, must agree with their bindings.
This projection is valid because the returned formals are never assigned.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)

def Program.values (p : Program) := p.actuals.map Value.primitive
def Program.begin (p : Program) := initial (literal []) (Arguments.visible root p.values) plain

def Program.link (p : Program) (strict : Bool) (i : Nat) :=
  linked (strict || p.directive) p.values.length p.formals i

def Change.cuts (i : Nat) : Change → Bool
  | .none => false
  | .erase j | .accessor j => decide (j = i)

def Program.coherent (p : Program) (h : Memory) :=
  match h.node control with
  | none => false
  | some o =>
    IteratorCells.everyIndex (fun i =>
      match Arguments.atIndex p.values i with
      | none => false
      | some v => decide ((Arguments.Binding.mk v true).sync (o.own (indexKey i)) =
          Arguments.Binding.mk v (!(p.change.cuts i)))) p.values.length

def Program.Coherent (p : Program) (h : Memory) :=
  ∃ o, h.node control = some o ∧ ∀ strict i, i < p.values.length →
    ∃ v, Arguments.atIndex p.values i = some v ∧
      (Arguments.Binding.mk v (p.link strict i)).sync (o.own (indexKey i)) =
        ⟨v,p.link strict i && !(p.change.cuts i)⟩

theorem synchronized {p : Program} {h} (ok : p.coherent h = true) : p.Coherent h := by
  rw [Program.coherent] at ok
  cases node : h.node control with
  | none => rw [node] at ok;cases ok
  | some o =>
    rw [node] at ok
    refine ⟨o,node,?_⟩
    intro strict i lt
    have entry := IteratorCells.everyIndex_ok ok i lt
    cases found : Arguments.atIndex p.values i with
    | none => rw [found] at entry;cases entry
    | some v =>
      rw [found] at entry
      refine ⟨v,rfl,?_⟩
      cases p.link strict i with
      | false => rfl
      | true => exact of_decide_eq_true entry

theorem activation (p : Program) (strict : Bool) :
    let o := Arguments.visible root p.values
    p.begin.node control = some o ∧ o.own lengthKey = some (Arguments.size p.values.length) ∧
    ∀ i v, p.values.length ≤ Arrays.maxLength → i < Arrays.maxLength →
      Arguments.atIndex p.values i = some v →
      (Arguments.Binding.mk v (p.link strict i)).sync (o.own (indexKey i)) =
        ⟨v,p.link strict i⟩ :=
  ⟨rfl,Arguments.initial_length ..,fun _ _ fit small seen =>
    (Arguments.Selection.initial root fit small seen (strict || p.directive) p.formals).2⟩

inductive Definition where
  | getterAt (i : Nat)
  | length (n : Nat)

def Definition.property : Definition → Key
  | .length .. => lengthKey
  | .getterAt i => indexKey i

def Definition.attributes : Definition → Object
  | .length n => plain.put (key "value") (.fresh (num n))
  | .getterAt _ => plain.put (key "get") (.fresh (.object getter))

def handlers : Properties.Hooks State :=
  ⟨ArrayCopy.inactive,fun _ i => decide (i = getter)⟩

def Definition.apply (h : Memory) (d : Definition) : Option Memory := do
  guard (checkedField h objectCtor (key "defineProperty") (.object defineId))
  let (id,u) := h.allocate d.attributes
  let (.normal v,t) ← Properties.defineProperty .object handlers u u.nodes.length
    (.object control) d.property (.object id) | none
  guard (decide (v = .object control))
  return t

def Definition.Applied (h : Memory) (d : Definition) (t : Memory) :=
  let (id,u) := h.allocate d.attributes
  Reads h objectCtor (key "defineProperty") (.object defineId) ∧
    Properties.defineProperty .object handlers u u.nodes.length (.object control) d.property
      (.object id) = some (Completion.normal (Objects.Value.object control),t)

theorem applied {h d t} (ok : Definition.apply h d = some t) : Definition.Applied h d t := by
  obtain ⟨_,m,ok⟩ := unpack ok
  obtain ⟨⟨status,u⟩,defined,rest⟩ := unpack ok
  cases status with
  | normal value =>
    obtain ⟨_,same,done⟩ := unpack rest
    cases done
    obtain rfl := of_decide_eq_true (guarded same)
    exact ⟨checked_get (guarded m),defined⟩
  | _ => cases rest
end JsProof.Test262.ArrayConcatItems
