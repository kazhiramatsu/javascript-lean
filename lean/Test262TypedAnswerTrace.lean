import Test262TypedAnswerMachine

/-!
Agreement with the original array-callback machine, strict and sloppy
this binding and each physical element read. The reduction seed is
observed as a read with no callback and no counter increment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswer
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

variable {xs : Column} {out : Trail Nat} {trial : Trial} {a : Snapshot}

def Trial.arguments (t : Trial) :=
  [Objects.Value.object callbackId] ++ t.extra.toList

structure Opens (t : Trial) (l : Layout) (n : Nat) : Prop where
  inherited : TypedCallback.Inherited l t.method
  accepts : TypedArrayBrands.call (l.store (.live n))
    (.object (TypedCallback.entry t.method).id) target t.arguments = none
  callable : (l.store (.live n)).callable (.object callbackId) = true
  checked : TypedArrays.validate (l.store (.live n)).slots (l.store (.live n)).load target =
    .normal (l.record (.live n))

theorem opens (t : Trial) {l : Layout} {n : Nat} (fits : l.view.Fits n) : Opens t l n := by
  have pair := TypedArrayStates.inherited_method (TypedCallback.found t.method) l (.live n) t.arguments
  have live := TypedArrayStates.live fits
  have check : TypedArrayBrands.checkReceiver (l.store (.live n)) target = none := by
    rw [TypedArrayBrands.checkReceiver,live]
  exact ⟨pair.1,pair.2.trans check,rfl,live⟩

structure Observed (xs : Column) (t : Trial) (a : Snapshot) (out : Trail Nat) : Prop where
  scalar : t.method.allocation xs.length = none
  arguments : t.method.folds = true ∨ t.extra = none
  execution : (t.plan xs).run initial = some out
  trace : Traversal (t.plan xs) initial (t.plan xs).loop.begin 0 out
  bounded : out.events.length ≤ xs.length
  physical : ∀ event ∈ out.events, event.index < xs.length ∧
    event.slot = .normal (some (a.value event.index))
  callbacks : ∀ event ∈ out.events, ∀ call, event.call = some call →
    ∃ prior result, Issued t.body prior call result
  result : out.result = .normal t.expected
  count : ∀ n, t.count = some n → out.heap.extra = n

theorem observed (small : xs.length ≤ 128) (yes : trial.accepts xs = true)
    (read : TypedCtorNew.Contents a xs) : ∃ out, Observed xs trial a out := by
  have bound : (trial.plan xs).length ≤ Arrays.maxLength := Nat.le_trans small (by decide)
  rw [Trial.accepts,Bool.and_eq_true,decide_eq_true_eq,TypedArrays.Callback.quick_eq bound] at yes
  obtain ⟨⟨pure,arguments⟩,finished⟩ := yes
  cases result : (trial.plan xs).run initial with
  | none => rw [result] at finished;cases finished
  | some out =>
    rw [result] at finished
    change trial.finished out = true at finished
    rw [Trial.finished,Bool.and_eq_true,decide_eq_true_eq] at finished
    have both := TypedArrays.Callback.checked (q:=trial.plan xs) bound result
    have steps : ArrayCallback.Visits (trial.plan xs).loop initial
        (trial.plan xs).loop.begin 0 out := (ArrayCallback.scan_iff.mp result).1
    refine ⟨out,pure,arguments,result,both.1,both.2,?_,?_,finished.1,?_⟩
    · intro event seen
      obtain ⟨h,pos,p,x,inside,get,rfl⟩ := TypedArrays.Callback.visited both.1 seen
      have hit := TypedArrays.Callback.in_bounds inside
      obtain ⟨d,equal⟩ := TypedArrayIndex.in_range.mpr
        (show (trial.plan xs).index pos < xs.length from hit)
      change TypedCallback.original xs ((trial.plan xs).index pos) = some x at get
      rw [TypedCallback.original,equal] at get
      cases get
      refine ⟨hit,?_⟩
      change Objects.Completion.normal (some (Objects.Value.primitive d)) = .normal (some (a.value ((trial.plan xs).index pos)))
      rw [read.2 _ _ equal]
    · intro event seen call called
      obtain ⟨prior,result,record⟩ := steps.called seen called
      exact ⟨prior,result,issued record⟩
    · intro n call
      have count := finished.2
      rw [call] at count
      exact of_decide_eq_true count
end JsProof.Test262.TypedAnswer
