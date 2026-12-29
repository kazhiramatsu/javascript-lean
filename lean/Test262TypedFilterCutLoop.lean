import Test262TypedTransformSpecies
import Test262TypedWithLoop

/-!
Filter reads each captured index. The first callback changes its source buffer. Kept entries remain JavaScript values until after species construction, including undefined for unavailable entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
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


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)

inductive Area where
  | detach | draftDetach | draftShrink
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Case where
  | number | first | detach | shrink
  deriving Repr, DecidableEq, Lean.ToExpr

def Case.area : Case → Area
  | .number | .first => .detach
  | .detach => .draftDetach
  | .shrink => .draftShrink

def Case.family : Case → Family
  | .number => .numeric
  | _ => .big

def Case.count : Case → Nat
  | .number | .first => 2
  | _ => 3

def Case.input : Case → Column
  | .number => [.number .posZero,.number .posZero]
  | .first => [.big 0,.big 0]
  | _ => [.big 1,.big 2,.big 3]

def Case.head : Case → Datum
  | .number => .number .posZero
  | .first => .big 0
  | _ => .big 1

def Case.kept : Case → Column
  | .number => [.number .posZero,.undef]
  | .first => [.big 0]
  | _ => [.big 1,.undef,.undef]

def Case.cell (c : Case) (i : Nat) := if i = 0 then c.head else Datum.undef

structure State where
  count : Nat := 0
  change : Option Case := none
  kept : Column := []

def initial : Heap State := ⟨[],{}⟩

def Case.get (c : Case) (h : Heap State) (i : Nat) : Option V :=
  if i = h.extra.count ∧ i < c.count then
    if i = 0 then (atIndex c.input i).map .primitive
    else if h.extra.change = some c then some .undef else none
  else none

def Case.args (c : Case) (i : Nat) : Invocation :=
  ⟨.object callbackId,.undef,[.primitive (c.cell i),ArrayCallback.indexValue i,target]⟩

def Case.invoke (c : Case) (h : Heap State) (inv : Invocation) : Option (Outcome State V) := do
  let i := h.extra.count
  guard (decide (inv = c.args i))
  let effect := if i = 0 then some c else h.extra.change
  let response := flag (decide (i = 0 ∨ c ≠ .first))
  return (.normal response,{h with extra:={h.extra with count:=i+1,change:=effect}})

def keep (h : Heap State) (i : Nat) (v : V) : Option (Outcome State Unit) := do
  let .primitive raw := v | none
  guard (decide (i = h.extra.kept.length))
  return (.normal (),{h with extra:={h.extra with kept:=h.extra.kept ++ [raw]}})

def Case.plan (c : Case) : Plan State :=
  ⟨⟨c.get,c.invoke,keep⟩,.filter,targetId,callbackId,none,c.count,resultId⟩

def Case.event (c : Case) (i : Nat) : Event :=
  ⟨i,.normal (some (.primitive (c.cell i))),some (c.args i)⟩

def Case.last (c : Case) : Trail State :=
  ⟨.normal (.object resultId),⟨[],c.count,some c,c.kept⟩,(List.range c.count).map c.event⟩

set_option exponentiation.threshold 4096 in
theorem trace (c : Case) : Traversal c.plan initial c.plan.loop.begin 0 c.last := by
  have bound : c.plan.length ≤ Arrays.maxLength := by cases c <;> decide
  have ran : c.plan.quick initial = some c.last := by cases c <;> rfl
  rw [TypedArrays.Callback.quick_eq bound] at ran
  exact (TypedArrays.Callback.checked bound ran).1

theorem seen {c : Case} {event : Event} (hit : event ∈ c.last.events) :
    event.index < c.count ∧ event = c.event event.index := by
  have memberOf : ∀ ns : List Nat, event ∈ ns.map c.event → event = c.event event.index ∧ event.index ∈ ns := by
    intro ns member
    induction ns with
    | nil => cases member
    | cons n ns ih =>
      cases member with
      | head => exact ⟨rfl,.head _⟩
      | tail _ rest => exact ⟨(ih rest).1,.tail _ (ih rest).2⟩
  obtain ⟨eq,bound⟩ := memberOf _ hit
  refine ⟨?_,eq⟩
  cases c <;> simp only [Case.count,List.range_succ,List.range_zero,List.nil_append,
    List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at bound
  all_goals
    rcases bound with h | h
    · rw [h];decide
    · first | rw [h];decide | rcases h with i | i <;> rw [i] <;> decide

structure Checked (c : Case) (a b : Snapshot) : Prop where
  original : a.record.id = targetId ∧ a.record.length = some c.count
  preserved : b.record.id = a.record.id ∧ b.record.view = a.record.view
  execution : Traversal c.plan initial c.plan.loop.begin 0 c.last
  effect : c.last.heap.extra.change = some c
  count : c.last.heap.extra.count = c.count
  collected : c.last.heap.extra.kept = c.kept
  physical : ∀ event ∈ c.last.events, event.index < c.count ∧ event = c.event event.index ∧
    fetches (if event.index = 0 then a else b) event.index (c.cell event.index)

theorem checked {c : Case} {a b : Snapshot} (source : Image a c.input)
    (id : a.record.id = targetId) (same : b.record.id = a.record.id ∧ b.record.view = a.record.view)
    (late : ∀ i, 0 < i → i < c.count → fetches b i .undef) : Checked c a b := by
  have size : c.input.length = c.count := by cases c <;> rfl
  have first : atIndex c.input 0 = some c.head := by cases c <;> rfl
  refine ⟨⟨id,source.size.trans (congrArg some size)⟩,same,trace _,rfl,rfl,rfl,?_⟩
  intro event hit
  obtain ⟨inside,record⟩ := seen hit
  refine ⟨inside,record,?_⟩
  by_cases zero : event.index = 0
  · rw [zero,ite_eq_left rfl]
    exact source.cells 0 _ first
  · rw [ite_eq_right zero,Case.cell,ite_eq_right zero]
    exact late _ (Nat.pos_of_ne_zero zero) inside
end JsProof.Test262.TypedFilterCut
