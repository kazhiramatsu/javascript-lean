import Test262TypedOfEditRealm
import Test262TypedStaticEditInspect

/-!
ECMA-262 (2025) §23.2.2.2. The of invocation constructs once,
then writes each original argument. Side effects happen at numeric
conversion, including for an index that will be invalid. Check every
asserted element both before and after the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOfEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Capacity)
open TypedStaticEdit (Image Painted Edited fresh)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open KeyedTable.Read (take Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (ordinary)
open TypedStaticGate.Id (ctor typed ofFn)
open TypedFromEdit (Memory State Config Event emit unsupported saved)

def order (p : Program) : List Event :=
  [.built [number 3],
    .edited (some p.first.size),.written 0 (.object one) (.live p.first.size),
    .edited (some p.second.size),.written 1 (.object two) (.live p.second.size),
    .written 2 (number p.third) (.live p.second.size)]

abbrev Completed (p : Program) (le : Bool) (z : End State) :=
  z.phase = .result ∧ z.status = .normal (.object q.target) ∧ z.heap.extra.bad = false ∧
  z.heap.extra.events.reverse = order p ∧ z.heap.extra.dest.capacity = .live p.second.size ∧
  z.heap.extra.dest.count (q.layout le) = p.after.length ∧
  p.zero.count (q.layout le) = p.before.length

def test (p : Program) (le : Bool) : Bool :=
  match invoke p le with
  | none => false
  | some z => decide (Completed p le z) &&
    TypedStaticEdit.cells p.zero (q.layout le) 0 p.before &&
    TypedStaticEdit.cells z.heap.extra.dest (q.layout le) 0 p.after

structure OutcomeFacts (p : Program) (le : Bool) (z : End State) : Prop where
  beforeLength : TypedFromEdit.Length q p.zero p.before.length
  before : TypedStaticEdit.Seen p.zero (q.layout le) 0 p.before
  called : Runs (context p) (ops p le) (initial p) .start z
  done : Completed p le z
  afterLength : TypedFromEdit.Length q z.heap.extra.dest p.after.length
  after : TypedStaticEdit.Seen z.heap.extra.dest (q.layout le) 0 p.after

theorem tested {p le} (ok : test p le = true) : ∃ z, OutcomeFacts p le z := by
  unfold test at ok
  cases ran : invoke p le with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨done,prior⟩ := Bool.and_eq_true_iff.mp pre
    have result := of_decide_eq_true done
    exact ⟨z,TypedFromEdit.length result.2.2.2.2.2.2,TypedStaticEdit.seen prior,
      TypedArrays.Static.sound ran,result,TypedFromEdit.length result.2.2.2.2.2.1,
      TypedStaticEdit.seen post⟩

abbrev Domain (p : Program) := p.start ≤ p.maximum ∧ p.maximum ≤ 4096 ∧ 3 ≤ p.start ∧
  p.first.size = 0 ∧ 3 ≤ p.second.size ∧ p.second.size ≤ p.maximum

def verify (p : Program) := decide (Domain p) && test p false && test p true

theorem skipped {p h g x} {le : Bool}
    (converted : TypedStaticEdit.convert (methods p) h (.object one) = some (x,g))
    (zero : g.extra.dest.capacity = .live 0) (fn : Calls State) :
    TypedArrayWrite.setIndexed (TypedStaticEdit.hook (methods p)) fn (q.layout le)
      (h.extra.dest.state h) (indexKey 0) (.object one) (.object q.target) =
      some (.normal true,g.extra.dest.state g) := by
  have miss : g.extra.dest.count (q.layout le) ≤ 0 := by
    unfold Image.count Image.snap
    rw [zero]
    dsimp only
    rw [TypedArrays.tracking_length rfl (Nat.zero_le 0)]
    change (0/1:Nat) ≤ 0
    rw [Nat.zero_div]
    exact Nat.le_refl _
  have saved := TypedStaticEdit.painted (d:=.number x)
    (TypedStaticEdit.outside miss (by decide))
  exact saved.indexed (TypedStaticEdit.typed rfl converted) fn

structure Passed (p : Program) : Prop where
  inputs : Domain p
  created : Created p
  methods : Method p
  orders : ∀ le, ∃ z, OutcomeFacts p le z

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨pre,little⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨room,big⟩ := Bool.and_eq_true_iff.mp pre
  refine ⟨of_decide_eq_true room,created p,method p,?_⟩
  intro le
  cases le
  · exact tested big
  · exact tested little

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedOfEdit
