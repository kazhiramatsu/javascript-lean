import Test262TypedCallbackChangeMutable

/-!
The receiver history is shared by all byte reads, the callback
effects and the final assertions. Dispatch agrees with the prototype
method for the selected element type. Distinct factory invocations
start with separate fresh backing stores.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)


variable {q : Task} {out : Trail Journal} {k : Element} {f : Factory} {little half : Bool}
  {mem : DataViews.Bytes} {S : Type} {c : Layout} {s : State S}

structure Validated (q : Task) : Prop where
  kind : q.family ≠ .all
  size : q.cells.length ≤ Arrays.maxLength
  input : q.sample.check = true
  result : ∃ out dest v state, q.run = some out ∧ q.destination out = some dest ∧
    out.result = .normal v ∧ q.expected.getD v = v ∧
    q.count.getD out.heap.extra.calls = out.heap.extra.calls ∧
    dest.checked q.family = true ∧ q.finish out = some state

theorem valid (ok : q.check = true) : Validated q := by
  cases run : q.run with
  | none => rw [Task.check,run] at ok;cases ok
  | some out =>
    rw [Task.check,run] at ok
    dsimp only [Id.run] at ok
    cases dest : q.destination out with
    | none => rw [dest] at ok;cases ok
    | some target =>
      rw [dest] at ok
      dsimp only at ok
      obtain ⟨head,final⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨prev,cast⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨before,got⟩ := Bool.and_eq_true_iff.mp prev
      obtain ⟨simple,input⟩ := Bool.and_eq_true_iff.mp before
      obtain ⟨kind,size⟩ := of_decide_eq_true simple
      cases done : q.finish out with
      | none => rw [done] at final;cases final
      | some state =>
        cases exit : out.result with
        | normal v =>
          rw [exit] at got
          obtain ⟨value,count⟩ := of_decide_eq_true got
          exact ⟨kind,size,input,out,target,v,state,run,dest,exit,value,count,cast,done⟩
        | _ => rw [exit] at got;cases got

def Fresh (q : Task) (c : Layout) (s : State S) (event : ArrayCallback.Event) :=
  event.index < q.cells.length ∧
  ∃ h x t, q.get h event.index = some x ∧ event.slot = .normal (some x) ∧
    Trace c s h.extra.steps t ∧ ReadAt c t event.index x

theorem fresh {event : ArrayCallback.Event}
    (initialView : Mirrors (image q.sample) c s)
    (steps : Traversal q.machine initial q.machine.loop.begin 0 out)
    (seen : event ∈ out.events) : Fresh q c s event := by
  obtain ⟨h,pos,progress,x,inside,got,rfl⟩ := TypedArrays.Callback.visited steps seen
  refine ⟨TypedArrays.Callback.in_bounds inside,h,x,?_⟩
  change q.get h (q.machine.index pos) = some x at got
  obtain ⟨mid,history,read⟩ := unpack got
  obtain ⟨t,exec,after⟩ := traced initialView history
  exact ⟨t,got,rfl,exec,fetched after read⟩

def Physical (q : Task) (out : Trail Journal) (a : Snapshot) :=
  ∀ (S : Type) (h : Heap S),
    let c := fromView a
    let s := fromHeap a h
    (∀ event ∈ out.events, Fresh q c s event) ∧
    ∃ t, Trace c s (out.heap.extra.steps ++ q.post) t

structure Visit (q : Task) (k : Element) (f : Factory) (little : Bool) : Prop where
  lookup : Inherited (q.sample.request.layout k f) q.method
  species : Species (q.sample.request.layout k f) (.live (q.sample.request.capacity k))
  ran : ∃ mem out dest v, Prepared q.sample k f little mem ∧
    q.destination out = some dest ∧ dest.Real k little ∧
    Traversal q.machine initial q.machine.loop.begin 0 out ∧
    Physical q out (q.sample.snapshot k f little mem) ∧
    (∀ event ∈ out.events, ∀ call, event.call = some call → ∀ mode,
        ∃ h result, Bound q mode call h result) ∧
    out.result = .normal v ∧ q.expected.getD v = v ∧
    q.count.getD out.heap.extra.calls = out.heap.extra.calls

theorem physical (checked : Validated q) (member : k ∈ q.family.elements half)
    (chosen : f ∈ q.sample.options flags) (le : Bool) : Visit q k f le := by
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared checked.input member chosen le
  obtain ⟨out,dest,v,state,run,output,exit,value,count,cast,finish⟩ := checked.result
  have visit := (TypedArrays.Callback.checked (q:=q.machine) checked.size run).1
  refine ⟨TypedCallback.lookup _ _,TypedCallback.identity _ _,mem,out,dest,v,ready,output,
    TypedCallback.built cast member le,visit,?_,?_,exit,value,count⟩
  · intro S h
    have kind := ((q.family.admitted k half).mp member).1
    have mirror := TypedArrayUpdate.prepared ready checked.kind kind h
    obtain ⟨t,trace,_⟩ := traced mirror finish
    exact ⟨fun _ seen => fresh mirror visit seen,t,trace⟩
  · intro event seen call issued mode
    have steps : ArrayCallback.Visits q.machine.loop initial
        q.machine.loop.begin 0 out := (ArrayCallback.scan_iff.mp run).1
    obtain ⟨h,result,sent⟩ := steps.called seen issued
    exact ⟨h,result,bound sent mode⟩

def selected (q : Task) (f : Factory) := if q.via then f else Factory.passthrough

theorem selected_mem (member : f ∈ TypedArraySetup.factories .mutable flags) (q : Task) :
    selected q f ∈ q.sample.options flags := by
  rw [Sample.options,selected]
  change (if q.via then f else Factory.passthrough) ∈
    (if q.via then TypedArraySetup.factories .mutable flags else flags.direct)
  cases q.via
  · rw [TypedArrayFamily.Features.only_passthrough]
    exact .head _
  · exact member

inductive Factories (visit : Factory → Element → Prop) (ks : List Element) : List Factory → Prop where
  | nil : Factories visit ks []
  | next {arg : Factory} : Visits (visit arg) ks → Factories visit ks fs → Factories visit ks (arg::fs)

theorem ordered {visit : Factory → Element → Prop} {ks : List Element} {fs : List Factory}
    (all : ∀ f ∈ fs, ∀ k ∈ ks, visit f k) : Factories visit ks fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    exact .next (TypedArrayFamily.visits_iff.mpr (all f (.head _)))
      (ih fun x seen => all x (.tail f seen))

def Ran (q : Task) := ∀ flags half le,
  Factories (fun f k => Visit q k (selected q f) le)
    (q.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem ran (ok : q.check = true) : Ran q := by
  intro flags half le
  exact ordered fun _ member _ kind => physical (valid ok) kind (selected_mem member _) le
end JsProof.Test262.TypedCallbackChange
