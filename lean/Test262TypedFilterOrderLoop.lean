import Test262TypedCallbackCountZero
import Test262TypedAnswerTrace

/-!
A counting filter whose callback always falls through. No element is kept. The final counter and empty kept list are established by induction over all lengths.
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

def job (fam : Family) (n : Nat) : Job :=
  ⟨false,targetId,callbackId,resultId,.primitive (FamilyZero fam),.undef,n⟩

def loop (fam : Family) (n : Nat) : Plan Counter :=
  {(job fam n).plan with method:=.filter}

def finishAt (fam : Family) (size i length : Nat) : Trail Counter :=
  let j := job fam size
  ⟨.normal (.object resultId),j.state size,j.events i length⟩

theorem counted (fam : Family) {size i length : Nat} (entire : i+length = size) :
    Traversal (loop fam size) ((job fam size).state i) {} i (finishAt fam size i length) := by
  induction length generalizing i with
  | zero =>
    have limit : ¬ i < (loop fam size).length := Nat.not_lt.mpr (Nat.le_of_eq entire.symm)
    have complete : finishAt fam size i 0 =
        ⟨(loop fam size).loop.finish {},(job fam size).state i,[]⟩ := by
      rw [← entire]
      rfl
    rw [complete]
    exact .done limit
  | succ n ih =>
    have next : i+1+n = size := (Nat.succ_add _ _).trans entire
    have inside : i < size := Nat.lt_of_lt_of_eq (Nat.le_add_right (i+1) n) next
    let j := job fam size
    let plan := loop fam size
    have index : plan.index i = i := Nat.zero_add _
    have read : plan.hooks.get (j.state i) (plan.index i) = some j.cell := by
      rw [index]
      exact ite_eq_left inside
    have tick : plan.loop.present (j.state i) {} (plan.index i) j.cell =
        some (.normal (.more {}),j.state (i+1)) := by rw [index];rfl
    have recorded : plan.event {} (plan.index i) j.cell = j.event i := by rw [index];rfl
    have run := Traversal.more (q:=plan) (p:=i) inside read tick rfl (ih next)
    rw [recorded] at run
    exact run

def opening : TypedAnswer.Trial := ⟨.filter,.fixed .undef,.undef,none,none⟩

def Collected (fam : Family) (n : Nat) (k : Element) (f : Factory) (le : Bool) :=
  let j := job fam n
  let q := loop fam n
  let s := source fam n
  let last := finishAt fam n 0 n
  TypedAnswer.Opens opening (s.request.layout k f) (s.request.capacity k) ∧
  Traversal q (j.state 0) q.loop.begin 0 last ∧
  last.heap.extra.calls = n ∧ last.heap.extra.writes = 0 ∧ last.events.length = n ∧
  ∃ mem, TypedArrayIndex.Prepared s k f le mem ∧ (s.record k f).length = some n ∧
    ∀ event ∈ last.events, event.index < n ∧ event = j.event event.index ∧
      event.slot = .normal (some ((s.snapshot k f le mem).value event.index))

theorem collected {fam : Family} {n : Nat} {k : Element} {f : Factory} {flags : Features}
    {half : Bool} (one : (source fam 1).check = true) (small : n ≤ 4096)
    (member : k ∈ fam.elements half) (off : flags.immutable = false)
    (chosen : f ∈ flags.factories) (le : Bool) : Collected fam n k f le := by
  have good := (TypedCallbackCount.expanded one small).1
  have choices : (source fam n).options flags = flags.factories := by
    obtain ⟨x,y,z⟩ := flags
    cases off
    cases x <;> cases y <;> rfl
  rw [← choices] at chosen
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared good member chosen le
  have full := (fam.admitted k true).mpr ⟨((fam.admitted k half).mp member).1,.inl rfl⟩
  have checked := (checked_all _ _).mp (Bool.and_eq_true_iff.mp good).2 k full
  have fits := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp checked).1 f
  refine ⟨TypedAnswer.opens _ fits,counted _ (Nat.zero_add _),rfl,rfl,
    TypedArrays.Callback.Count.length _ _ _,mem,ready,
    ready.length.trans (congrArg some (TypedCallbackCount.length _ _)),?_⟩
  intro event hit
  obtain ⟨j,_,bound,rfl⟩ := TypedArrays.Callback.Count.position hit
  rw [Nat.zero_add] at bound
  refine ⟨bound,rfl,?_⟩
  change _ = Objects.Completion.normal (some (((source fam n).snapshot k f le mem).value j))
  rw [TypedCallbackCount.physical ready bound]
  rfl
end JsProof.Test262.TypedFilterOrder
