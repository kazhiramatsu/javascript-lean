import FlowClassEditMethods

/-! A trace contains the completed prefix and the first failing action,
    if any. A normal action alone transfers control to the remaining jobs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EditSchedule
open Objects
open Objects.ArrayEdit (Action Ops)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.ArrayEdit (Trace Steps)

abbrev Walk (S Q R : Type) := Plan (Heap S) Q R (Trace S)

def stop (status : Objects.Completion Unit) (log : List Action) : Walk S Q R :=
  .read fun h => .done ⟨status,h,log⟩

def walk (m : Methods S Q R) : List Action → Walk S Q R
  | [] => stop (.normal ()) []
  | a::rest => (action m a).bind fun
    | .normal () => (walk m rest).bind fun tr => .done (tr.prepend a)
    | .throwValue e => stop (.throwValue e) [a]
    | .typeError => stop .typeError [a]

theorem forward (ok : Models sys m ops) {h xs tr}
    (steps : Steps ops h xs tr) : Runs sys (walk m xs) h tr tr.heap := by
  induction steps with
  | done => exact .read .done
  | more first _ ih =>
    rw [walk]
    exact Runs.bind ((action_iff ok _).mpr first) (Runs.bind ih .done)
  | typeError failed | thrown failed =>
    rw [walk]
    exact Runs.bind ((action_iff ok _).mpr failed) (.read .done)

theorem back (ok : Models sys m ops) {h xs tr t}
    (ran : Runs sys (walk m xs) h tr t) : Steps ops h xs tr ∧ tr.heap = t := by
  induction xs generalizing h tr t with
  | nil =>
    rw [walk,stop,Runs.read_iff] at ran
    cases ran
    exact ⟨.done,rfl⟩
  | cons a rest ih =>
    rw [walk,Runs.bind_iff] at ran
    obtain ⟨x,u,first,last⟩ := ran
    have head := (action_iff ok a).mp first
    cases x with
    | normal token =>
      cases token
      obtain ⟨r,w,more,done⟩ := Runs.bind_iff.mp last
      cases done
      obtain ⟨tail,same⟩ := ih more
      exact ⟨.more head tail,same⟩
    | throwValue e =>
      have done := Runs.read_iff.mp last
      cases done
      exact ⟨.thrown head,rfl⟩
    | typeError =>
      have done := Runs.read_iff.mp last
      cases done
      exact ⟨.typeError head,rfl⟩

theorem walked {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops) {xs h tr t} :
    VM.Trace e (VM.start (walk m xs) h) (VM.start (.done tr) t) ↔
      Steps ops h xs tr ∧ tr.heap = t := by
  rw [VM.execution_iff]
  exact ⟨back ok,fun ⟨steps,same⟩ => same ▸ forward ok steps⟩

end JsProof.Flow.EditSchedule
