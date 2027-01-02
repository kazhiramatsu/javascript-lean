import FlowTypedInputAttempt

/-! A replacement iterator remains installed for subsequent calls.
Each call has a finite frame budget and observes the result on the
heap left by the very same execution. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputComposition
open TypedInput
open TypedStaticGate (State Event Memory iteratorKey errorObject)
open TypedStaticGate.Id (src)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
variable {p : TypedInput.Program} {s : Source} {e : Element} {h t : Memory}
  {out : End TypedStaticGate.State} {a : TypedInput.Attempt} {w : Write}
open Flow.TypedSequence (construct)
open Flow.Linear (isolate isolate_iff)
variable {xs ys : List TypedInput.Attempt}

def one (s : Source) (e : Element) (a : TypedInput.Attempt) (n : Nat) : Code Memory Unit :=
  (update s a.write).bind fun _ =>
    (construct (port s) (ops s) e request n).bind fun answer =>
      .read fun t =>
        (isolate () (observed s a ⟨answer.1,answer.2,t⟩)).bind fun _ => .done ()

theorem one_iff :
    (∃ n, Trace (one s e a n) h () t) ↔
    ∃ u out, Updated s h a.write u ∧ Derivation s a e u out ∧ out.heap = t := by
  constructor
  · rintro ⟨n,ran⟩
    rw [one,Trace,Flow.VM.execution_iff,Runs.bind_iff] at ran
    obtain ⟨⟨⟩,u,changed,rest⟩ := ran
    obtain ⟨⟨phase,status⟩,w,body,endOf⟩ := Runs.bind_iff.mp rest
    rw [Runs.read_iff,Runs.bind_iff] at endOf
    obtain ⟨⟨⟨⟩,⟨⟩⟩,_,receipt,last⟩ := endOf
    cases last
    obtain ⟨checked,rfl⟩ := isolate_iff.mp receipt
    exact ⟨u,⟨phase,status,w⟩,update_iff.mp (Flow.VM.execution_iff.mpr changed),
      derived_iff.mp ⟨⟨n,Flow.VM.execution_iff.mpr body⟩,Flow.VM.execution_iff.mpr checked⟩,rfl⟩
  · rintro ⟨u,⟨phase,status,t⟩,changed,proof,rfl⟩
    obtain ⟨⟨n,body⟩,receipt⟩ := derived_iff.mpr proof
    refine ⟨n,?_⟩
    rw [one,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    exact ⟨(),u,Flow.VM.execution_iff.mp (update_iff.mpr changed),
      Runs.bind_iff.mpr ⟨(phase,status),t,Flow.VM.execution_iff.mp body,
        .read (Runs.bind_iff.mpr ⟨((),()),t,isolate_iff.mpr
          ⟨Flow.VM.execution_iff.mp receipt,rfl⟩,.done⟩)⟩⟩

def steps (s : Source) (e : Element) : List TypedInput.Attempt → List Nat → Code Memory Unit
  | [],[] => .done ()
  | a::xs,n::ns => (one s e a n).bind fun _ => steps s e xs ns
  | [],_::_ | _::_,[] => .blocked "missing or unused frame budget"

def Chain (s : Source) (e : Element) (xs : List TypedInput.Attempt) (h t : Memory) :=
  ∃ bounds, Trace (steps s e xs bounds) h () t

theorem empty : Chain s e [] h t ↔ h = t := by
  constructor
  · rintro ⟨_ | ⟨n,ns⟩,ran⟩ <;> rw [steps,Trace,Flow.VM.execution_iff] at ran <;> cases ran
    rfl
  · rintro rfl
    exact ⟨[],.refl⟩

theorem cons :
    Chain s e (a::xs) h t ↔
      ∃ u out, Updated s h a.write u ∧ Derivation s a e u out ∧ Chain s e xs out.heap t := by
  constructor
  · rintro ⟨_ | ⟨n,ns⟩,ran⟩ <;> rw [steps,Trace,Flow.VM.execution_iff] at ran
    · cases ran
    · obtain ⟨⟨⟩,w,first,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨u,z,set,exec,rfl⟩ := one_iff.mp ⟨n,Flow.VM.execution_iff.mpr first⟩
      exact ⟨u,z,set,exec,ns,Flow.VM.execution_iff.mpr rest⟩
  · rintro ⟨u,z,set,exec,ns,rest⟩
    obtain ⟨n,first⟩ := one_iff.mpr ⟨u,z,set,exec,rfl⟩
    exact ⟨n::ns,Flow.VM.execution_iff.mpr ((Flow.VM.execution_iff.mp first).bind
      (Flow.VM.execution_iff.mp rest))⟩

theorem append : Chain s e (xs ++ ys) h t ↔
    ∃ u, Chain s e xs h u ∧ Chain s e ys u t := by
  induction xs generalizing h with
  | nil =>
    exact ⟨fun all => ⟨h,empty.mpr rfl,all⟩,fun ⟨_,start,ran⟩ => (empty.mp start).symm ▸ ran⟩
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨u,z,change,exec,body⟩
      obtain ⟨mid,before,after⟩ := ih.mp body
      exact ⟨mid,cons.mpr ⟨u,z,change,exec,before⟩,after⟩
    · rintro ⟨mid,before,after⟩
      obtain ⟨u,z,change,exec,rest⟩ := cons.mp before
      exact ⟨u,z,change,exec,ih.mpr ⟨mid,rest,after⟩⟩

end JsProof.Test262.TypedInputComposition
