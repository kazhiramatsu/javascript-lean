import FlowClassBindingsBlock
import Test262ClassBindingsInitialize

/-! Initialize public and private slots in order, including a possible
    assignment to an outer binding before a public field is defined. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {d : Definition} {s t : State} {b : Boundary}

def save (v : V) : Option String → Task Unit
  | none => .done ()
  | some name => write none name v

theorem save_iff {v dest} :
    Runs machine (save v dest) s () t ↔ assignField s v dest = some t := by
  cases dest with
  | none => rw [save,Runs.done_iff,and_iff_right rfl,assignField,Option.some.injEq]
  | some => exact write_iff

def element (d : Definition) : Element → Task Boundary
  | .method .. => normal
  | .block b => block d b.localBinding b.code
  | .field k dest expr =>
    (expression d none expr).bind fun v =>
    (save v dest).bind fun _ =>
    (update (fun s => s.store k v)).bind fun _ => normal
  | .hidden k v =>
    (update (fun s => s.addPrivate k v)).bind fun _ => normal

theorem element_iff {item} :
    Runs machine (element d item) s b t ↔ Initialized d s item b ∧ b.state = t := by
  constructor
  · intro ran
    cases item with
    | method =>
      have last := Runs.read_iff.mp ran
      cases last
      exact ⟨.method,rfl⟩
    | block =>
      obtain ⟨ok,eq⟩ := block_iff.mp ran
      exact ⟨.block ok,eq⟩
    | field =>
      obtain ⟨_,_,one,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨ok,rfl⟩ := (expression_iff _ _ _).mp one
      obtain ⟨⟨⟩,_,store,last⟩ := Runs.bind_iff.mp rest
      have last := Runs.read_iff.mp (update_bind.mp last)
      cases last
      exact ⟨.field ok (save_iff.mp store),rfl⟩
    | hidden =>
      have last := Runs.read_iff.mp (update_bind.mp ran)
      cases last
      exact ⟨.hidden,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | method => exact .read .done
    | block trace => exact block_iff.mpr ⟨trace,rfl⟩
    | field got saved =>
      exact Runs.bind_iff.mpr ⟨_,_,(expression_iff _ _ _).mpr ⟨got,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,save_iff.mpr saved,update_bind.mpr (.read .done)⟩⟩
    | hidden => exact update_bind.mpr (.read .done)

def elements (d : Definition) := chain (element d)

theorem elements_iff {xs} :
    Runs machine (elements d xs) s b t ↔ Sequence d s xs b ∧ b.state = t := by
  constructor
  · induction xs generalizing s b with
    | nil =>
      intro run
      have last := Runs.read_iff.mp run
      cases last
      exact ⟨.done,rfl⟩
    | cons x xs ih =>
      intro run
      obtain ⟨prior,_,ran,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨one,rfl⟩ := element_iff.mp ran
      cases prior with
      | normal =>
        obtain ⟨tail,eq⟩ := ih rest
        exact ⟨.next one tail,eq⟩
      | thrown =>
        cases rest
        exact ⟨.stop one,rfl⟩
  · rintro ⟨ok,rfl⟩
    induction ok with
    | done => exact .read .done
    | next one _ ih => exact Runs.bind_iff.mpr ⟨_,_,element_iff.mpr ⟨one,rfl⟩,ih⟩
    | stop one => exact Runs.bind_iff.mpr ⟨_,_,element_iff.mpr ⟨one,rfl⟩,.done⟩

def complete (d : Definition) : Boundary → Task Unit
  | .normal _ =>
    match d.rescue with
    | none => update fun s => s.put d.form.holder .constructor
    | some _ => .done ()
  | .thrown _ =>
    match d.rescue with
    | some rescue => assign rescue.dest .errorObject
    | none => .blocked "uncaught class initializer exception"

theorem complete_iff :
    Runs machine (complete d b) b.state () t ↔ Completed d b t := by
  constructor
  · intro ran
    cases b with
    | normal =>
      rw [complete] at ran
      cases r : d.rescue with
      | none =>
        rw [r] at ran
        cases update_iff.mp ran
        exact .published r
      | some =>
        rw [r] at ran
        cases ran
        exact .localClass r
    | thrown =>
      rw [complete] at ran
      cases r : d.rescue with
      | none => rw [r] at ran; cases ran
      | some =>
        rw [r] at ran
        exact .caught r (assign_iff.mp ran)
  · intro ok
    cases ok with
    | published r => rw [complete,r]; exact update_iff.mpr rfl
    | localClass r => rw [complete,r]; exact .done
    | caught r saved => rw [complete,r]; exact assign_iff.mpr saved

end JsProof.Test262.ClassBindings.BindingFlow
