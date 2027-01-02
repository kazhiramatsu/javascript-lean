import FlowTypedSequenceBatch

/-! In a factory loop the result records each selected factory and
element together with the corresponding execution result. A separate
predicate can quantify over possible representations of the resulting
bytes. Empty loops impose no obligations on absent callbacks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}
variable {fs : List Factory} {kinds : List Element}
  {step : Nat → Factory → Element → Code Unit B} {answer : Factory → Element → B}
  {side good : Factory → Element → Prop}

def retain (step : Element → Code Unit B) (e : Element) : Code Unit (Element × B) :=
  (step e).bind fun result => .done (e,result)

theorem retain_iff {call : Element → Code Unit B} {v : B} {e : Element} :
    Trace (retain call e) () (e,v) () ↔ Trace (call e) () v () := by
  rw [retain,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨x,⟨⟩,ran,done⟩
    cases done
    exact ran
  · exact fun ran => ⟨v,(),ran,.done⟩

def row (step : Factory → Element → Code Unit B) (kinds : List Element) (f : Factory) :
    Code Unit (Factory × List (Element × B)) :=
  (compile (retain (step f)) kinds).bind fun results => .done (f,results)

def expectedRow (answer : Factory → Element → B) (kinds : List Element) (f : Factory) :=
  (f,kinds.map fun e => (e,answer f e))

theorem row_iff {call : Factory → Element → Code Unit B} {f : Factory} :
    Trace (row call kinds f) () (expectedRow answer kinds f) () ↔
      ∀ e ∈ kinds, Trace (call f e) () (answer f e) () := by
  rw [row,expectedRow,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨seen,⟨⟩,all,done⟩
    cases done
    exact fun e mem => retain_iff.mp (batch_iff.mp (Flow.VM.execution_iff.mpr all) e mem)
  · intro all
    exact ⟨_,(),Flow.VM.execution_iff.mp (batch_iff.mpr
      fun e mem => retain_iff.mpr (all e mem)),.done⟩

def Grid (step : Nat → Factory → Element → Code Unit B) (answer : Factory → Element → B)
    (side : Factory → Element → Prop) (fs : List Factory) (kinds : List Element) :=
  Eventually (fun n => Trace (compile (row (step n) kinds) fs) ()
    (fs.map (expectedRow answer kinds)) ()) ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, side f e

theorem grid_iff (one : ∀ f e,
    (Eventually (fun n => Trace (step n f e) () (answer f e) ()) ∧ side f e) ↔ good f e) :
    Grid step answer side fs kinds ↔ ∀ f ∈ fs, TypedArrayFamily.Visits (good f) kinds := by
  have each (f) :
      Eventually (fun n => Trace (row (step n) kinds f) () (expectedRow answer kinds f) ()) ↔
      ∀ e ∈ kinds, Eventually (fun n => Trace (step n f e) () (answer f e) ()) :=
    (eventual_iff fun _ => row_iff).trans together
  rw [Grid,batch_bound]
  constructor
  · rintro ⟨all,extra⟩ f mem
    exact TypedArrayFamily.visits_iff.mpr fun e inside =>
      (one f e).mp ⟨(each f).mp (all f mem) e inside,extra f mem e inside⟩
  · intro all
    have complete := fun f mem e inside =>
      (one f e).mpr (TypedArrayFamily.visits_iff.mp (all f mem) e inside)
    exact ⟨fun f mem => (each f).mpr fun e inside => (complete f mem e inside).1,
      fun f mem e inside => (complete f mem e inside).2⟩

end JsProof.Test262.TypedSequencePlans
