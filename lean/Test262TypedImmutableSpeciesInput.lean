import Test262TypedImmutableGatePrepare
import Test262TypedImmutableSpeciesRead

/-!
Each helper factory produces a live readable source. Mutable factories
use the ordinary setup and final dense storage, including the grow and
shrink steps. Immutable inputs use the byte transfer proof instead.
Snapshots are local to each construction. Projecting the receiver to
the property heap uses a fresh object and a disjoint buffer identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

def sample (xs : Column) : TypedArrayIndex.Sample := ⟨.all,true,false,false,xs⟩

def receiver (a : Snapshot) : Witness :=
  {a.record with id:=0,view:={a.record.view with buffer:=11}}

def projected (a : Snapshot) : Snapshot :=
  ⟨receiver a,a.little,fun _ i => a.bytes a.record.view.buffer i⟩

theorem renamed (a : Snapshot) (i : Nat) : (projected a).value i = a.value i := rfl

inductive Allocated (e : Element) (le : Bool) (xs : Column) : Factory → Snapshot → Prop where
  | mutable (built : TypedArrayIndex.Prepared (sample xs) e f le h) :
      Allocated e le xs f ((sample xs).snapshot e f le h)
  | frozen (ready : Prepared e le xs w) :
      Allocated e le xs .immutable ⟨full e xs.length 1,le,w.bytes⟩

structure Source (e : Element) (le : Bool) (xs : Column) (f : Factory) (a : Snapshot) : Prop where
  made : Allocated e le xs f a
  kind : a.record.view.element = e
  size : a.record.length = some xs.length
  read : ∀ i v, atIndex xs i = some v → a.value i = .primitive v
  indexed : TypedSpan.Indexed (receiver a) a.little (projected a).bytes xs

variable {xs : Column} {e : Element} {le : Bool} {f : Factory}
  {flags : Features} {a : Snapshot}

theorem readable (made : Allocated e le xs f a) (small : xs.length ≤ 10) :
    Source e le xs f a := by
  have size : (receiver a).length = a.record.length := rfl
  suffices h : a.record.view.element = e ∧ a.record.length = some xs.length ∧
      ∀ i v, atIndex xs i = some v → a.value i = .primitive v by
    exact ⟨made,h.1,h.2.1,h.2.2,TypedSpan.indexed (size.trans h.2.1) small h.2.2⟩
  cases made with
  | mutable built =>
    exact ⟨rfl,built.length,fun i _ hit => built.liveValue rfl i hit⟩
  | frozen ready =>
    refine ⟨rfl,length ..,?_⟩
    intro i v hit
    obtain ⟨_,built,moved⟩ := ready.data
    have read := built.writes.read hit
    rw [Nat.zero_add] at read
    have step := moved.lane le (TypedArrayIndex.in_range.mp ⟨_,hit⟩)
    exact (congrArg (format e).decode step).trans read

theorem input (exact : xs.all (TypedArrayIndex.exactCell e) = true)
    (small : xs.length ≤ 10) (le : Bool) (visit : f ∈ flags.factories) :
    ∃ a, Source e le xs f a := by
  by_cases immutable : f = .immutable
  · cases immutable
    obtain ⟨_,wrote⟩ := TypedImmutableGate.build exact small le 0
    obtain ⟨_,view⟩ := TypedImmutableGate.prepare wrote small
    exact ⟨_,readable (.frozen view) small⟩
  have mutable : f ∈ TypedArraySetup.factories .mutable flags :=
    List.mem_filter.mpr ⟨visit,Bool.and_eq_true_iff.mpr ⟨decide_eq_true immutable,
      (Bool.or_eq_true _ _).mpr (.inl (decide_eq_true (.inl rfl)))⟩⟩
  have ok : (sample xs).request.ok e = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans small (show 10 ≤ 4096 by decide)),rfl⟩
  obtain ⟨mem,writes⟩ := TypedArrayIndex.fill (w:=(sample xs).record e f) exact le 0 zeros
  have built : TypedArrayIndex.Prepared (sample xs) e f le mem :=
    ⟨TypedArraySetup.built ok mutable,TypedArrayIndex.length ok f,writes,
      (fun bad => by cases bad),(fun bad => by cases bad)⟩
  exact ⟨_,readable (.mutable built) small⟩
end JsProof.Test262.TypedImmutableSpecies
