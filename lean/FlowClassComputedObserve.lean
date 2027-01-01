import FlowClassComputedSet
import FlowClassComputedState

/-!
Select the receiver before evaluating the key. A write in the key
expression changes the global seen later. An accessor can independently
update the heap, including the cell observed by a following binding read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

def binding (name : String) : ScriptStep Datum :=
  .read fun s =>
  if s.global = .cell name then .done s.heap.extra.cell
  else requireSome (s.global.read name) (fun p => .done p.datum)

def invokeAccess (i : ObjectId) (key : Key) (op : Access) : ScriptStep Datum :=
  (onHeap (access i key op)).bind fun
    | .primitive v => .done v
    | _ => .blocked "expected a primitive observation"

def inspectAccess (i : ObjectId) (e : Expression) (str : Bool) (op : Access) :
    ScriptStep Datum :=
  (evaluate e).bind fun v => requireSome (referenceKey v str) (fun key => invokeAccess i key op)

def actual : Actual → ScriptStep Datum
  | .binding x => binding x
  | .access receiver e str op =>
    .read fun s => requireSome (receiver.resolve s.heap) (fun i => inspectAccess i e str op)

variable {s t : State} {v : Datum} {i : ObjectId} {key : Key} {op : Access}
  {e : Expression} {str : Bool} {a : Actual}

theorem invoke_access :
    Runs machine (invokeAccess i key op) s v t ↔
      applyAccess s.heap i key op = some (.normal (.primitive v),t.heap) ∧
      s.global = t.global := by
  rw [invokeAccess,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,first,last⟩
    cases x with
    | primitive value =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      obtain ⟨got,same⟩ := on_heap.mp first
      exact ⟨access_iff.mp got,same⟩
    | _ => cases last
  · rintro ⟨ok,same⟩
    exact ⟨.primitive v,t,on_heap.mpr ⟨access_iff.mpr ok,same⟩,.done⟩

theorem inspect_access :
    Runs machine (inspectAccess i e str op) s v t ↔
      ∃ x k, e.eval s.global = some (x,t.global) ∧ referenceKey x str = some k ∧
        applyAccess s.heap i k op = some (.normal (.primitive v),t.heap) := by
  rw [inspectAccess,computed_key]
  constructor
  · rintro ⟨x,g,k,eval,key,ran⟩
    obtain ⟨access,eq⟩ := invoke_access.mp ran
    change g = t.global at eq
    subst g
    exact ⟨_,_,eval,key,access⟩
  · rintro ⟨x,k,eval,key,access⟩
    exact ⟨x,t.global,k,eval,key,invoke_access.mpr ⟨access,rfl⟩⟩

theorem actual_iff :
    Runs machine (actual a) s v t ↔ WithComputed.observe s a = some (v,t) := by
  cases a with
  | binding name =>
    rw [actual,binding,Runs.read_iff,WithComputed.observe]
    split
    · exact Flow.Effect.Implements.done _
    · cases s.global.read name with
      | none => constructor <;> intro bad <;> cases bad
      | some p => exact Flow.Effect.Implements.done _
  | access receiver expr str op =>
    rw [actual,Runs.read_iff,required,WithComputed.observe]
    constructor
    · rintro ⟨r,resolve,run⟩
      obtain ⟨x,k,eval,key,access⟩ := inspect_access.mp run
      dsimp only [Option.bind_eq_bind]
      rw [resolve]
      dsimp only [Option.bind_some]
      rw [eval]
      dsimp only [Option.bind_some]
      rw [key]
      dsimp only [Option.bind_some]
      rw [access]
      rfl
    · dsimp only [Option.bind_eq_bind]
      cases resolve : receiver.resolve s.heap with
      | none => intro bad; cases bad
      | some r =>
        dsimp only [Option.bind_some]
        cases eval : expr.eval s.global with
        | none => intro bad; cases bad
        | some pair =>
          obtain ⟨x,g⟩ := pair
          dsimp only [Option.bind_some]
          cases key : referenceKey x str with
          | none => intro bad; cases bad
          | some k =>
            dsimp only [Option.bind_some]
            cases result : applyAccess s.heap r k op with
            | none => intro bad; cases bad
            | some pair =>
              obtain ⟨c,h⟩ := pair
              cases c with
              | throwValue | typeError => intro bad; cases bad
              | normal w =>
                cases w with
                | object | symbol => intro bad; cases bad
                | primitive a =>
                  intro ok
                  cases ok
                  exact ⟨r,rfl,inspect_access.mpr ⟨x,k,eval,key,result⟩⟩

def sample (a : Assertion) : ScriptStep Datum :=
  match a.before with
  | none => actual a.actual
  | some w => (actual w.actual).bind fun _ => actual a.actual

theorem sample_iff {a : Assertion} :
    Runs machine (sample a) s v t ↔ WithComputed.sample s a = some (v,t) := by
  rw [sample,WithComputed.sample]
  cases a.before with
  | none => exact actual_iff
  | some w =>
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,write,read⟩
      rw [actual_iff.mp write]
      exact actual_iff.mp read
    · cases write : WithComputed.observe s w.actual with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨value,u⟩ := pair
        exact fun ok => ⟨value,u,actual_iff.mpr write,actual_iff.mpr ok⟩

end JsProof.Test262.Classes.ComputedFlow
