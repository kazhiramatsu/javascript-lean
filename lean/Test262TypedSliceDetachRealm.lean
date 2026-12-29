import Test262TypedSliceDetachShape

/-!
Projection of the local species-holder heap. The positive-count
callback installs the holder via sample.constructor, then writes the
species property via that reference. In the two-call scripts the holder
is populated first. Each new sample is projected at local id 0, and the
holder node is retained across the two calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)
open TypedSpecies (Edit Changed Applied applyEdit changed perform applied)

def holder : Edit := .write .own (.object 3)
def assign : Edit := .write .species (.object customId)
def getter : Edit := .getter .own false

def populated := (perform initial 3 assign).getD initial
def boxed := (applyEdit initial holder).getD initial
def installed : Memory := (applyEdit boxed assign).getD boxed
def attached : Memory := (applyEdit populated holder).getD populated
def access : Memory := (applyEdit initial getter).getD initial

def realm (a : Task) :=
  match a.hook with
  | .getter => access
  | _ => if a.run = Scenario.positive then installed else attached

inductive Installed : Task → Memory → Prop where
  | getterOnly : Changed initial getter h → Installed ⟨s,.getter⟩ h
  | afterSample : k ≠ Hook.getter → Changed initial holder m → Changed m assign h →
      Installed ⟨.positive,k⟩ h
  | beforeSample : k ≠ Hook.getter → s ≠ Scenario.positive → Applied initial 3 assign m →
      Changed m holder h → h.node 3 = m.node 3 → Installed ⟨s,k⟩ h

theorem initialized (a : Task) : Installed a (realm a) := by
  obtain ⟨s,k⟩ := a
  by_cases read : k = .getter
  · cases read; exact .getterOnly (changed rfl)
  cases s with
  | positive =>
    have exactState : realm ⟨.positive,k⟩ = installed := by
      cases k <;> first | rfl | exact (read rfl).elim
    rw [exactState]
    exact .afterSample (m:=boxed) read (changed rfl) (changed rfl)
  | empty =>
    have exactState : realm ⟨.empty,k⟩ = attached := by
      cases k <;> first | rfl | exact (read rfl).elim
    rw [exactState]
    exact .beforeSample (m:=populated) read (by decide) (applied rfl) (changed rfl) rfl
  | cancel =>
    have exactState : realm ⟨.cancel,k⟩ = attached := by
      cases k <;> first | rfl | exact (read rfl).elim
    rw [exactState]
    exact .beforeSample (m:=populated) read (by decide) (applied rfl) (changed rfl) rfl

inductive Event where
  | get (fn : ObjectId) (self : V) (args : List V)
  | detach (id : ObjectId)
  | increment
  | construct (ctor : ObjectId) (args : List V)
  | make (kind : Element) (n : Nat)
  deriving Repr

structure State where
  counter : Nat
  off : Option ObjectId := none
  events : List Event := []
  deriving Repr

abbrev History := Heap State

def entry (a : Task) : History := ⟨(realm a).nodes,{counter:=a.run.before}⟩

def emit (h : History) (x : Event) : History :=
  {h with extra:={h.extra with events:=h.extra.events ++ [x]}}

def detach (h : History) (id : Nat) : History :=
  let h := emit (emit h (.detach id)) .increment
  {h with extra:={h.extra with off:=some id,counter:=h.extra.counter+1}}

def read : Calls State := fun id self args h =>
  if id = 4 ∧ self = .object 0 ∧ args = [] then
    (.normal .undef,detach (emit h (.get id self args)) sourceBuffer)
  else (.typeError,h)

def selection : SpeciesConstructor.Ops State :=
  ⟨2,2,read,4,fun _ i => decide (i = 2 ∨ i = customId)⟩

def selected (a : Task) : History :=
  if a.hook = Hook.getter then detach (emit (entry a) (.get 4 (.object 0) [])) sourceBuffer
  else entry a

theorem choice (a : Task) : Selected selection (entry a) 0
    (.normal a.hook.constructor,selected a) := by
  obtain ⟨s,k⟩ := a
  cases k <;> cases s <;> exact SpeciesConstructor.run_iff.mp rfl
end JsProof.Test262.TypedSliceDetach
