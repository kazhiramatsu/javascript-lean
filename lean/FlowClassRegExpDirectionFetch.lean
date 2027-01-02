import FlowClassRegExpDirectionBind

/-! Both paths fetch from the live global object. The executable path also
    checks the exact own descriptor in the backing object. The relational
    path requires only the value and an unchanged heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectionalVar.BindingFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpDirectional (Expected)
open RegExpDirectional.DirectionFlow (create create_iff exec exec_iff send send_iff
  exact_exec exact_send inspectPlan inspect_iff inspect_exact)
open StringBoundGlobal

def observe (exactSlot : Bool) (name : String) : Command Cell :=
  .read fun e => fetch (e.binding name) fun v =>
    let k := key name
    let read := GlobalFlow.read k v.value
    (heap.embed (if exactSlot then (GlobalFlow.matchesSlot k v.value).bind fun _ => read
      else read)).bind fun _ => .done v

theorem observe_iff {e name v g} :
    Runs machine (observe false name) e v g ↔ Observed e name v ∧ g = e := by
  rw [observe,Runs.read_iff]
  constructor
  · intro ran
    cases hit : e.binding name with
    | none => rw [hit] at ran; cases ran
    | some w =>
      rw [hit] at ran
      obtain ⟨_,u,read,done⟩ := Runs.bind_iff.mp ran
      cases done
      obtain ⟨t,read,same⟩ := heap.frame.mp read
      obtain ⟨yes,rfl⟩ := GlobalFlow.read_iff.mp read
      exact ⟨⟨hit,yes⟩,same.symm⟩
  rintro ⟨⟨hit,read⟩,rfl⟩
  rw [hit]
  exact .bind (heap.frame.mpr ⟨_,GlobalFlow.read_iff.mpr ⟨read,rfl⟩,rfl⟩) .done

theorem observe_exact {e name v g} :
    Runs machine (observe true name) e v g ↔ e.read name = some v ∧ g = e := by
  rw [observe,Runs.read_iff,Env.read]
  constructor
  · intro ran
    cases hit : e.binding name with
    | none => rw [hit] at ran; cases ran
    | some w =>
      rw [hit] at ran
      obtain ⟨_,u,read,done⟩ := Runs.bind_iff.mp ran
      cases done
      obtain ⟨t,read,same⟩ := heap.frame.mp read
      obtain ⟨yes,rfl⟩ := GlobalFlow.exact_read.mp read
      refine ⟨?_,same.symm⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      dsimp only [heap] at yes
      rw [decide_eq_true yes]
      rfl
  rintro ⟨ok,rfl⟩
  obtain ⟨w,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  rw [hit]
  exact .bind (heap.frame.mpr ⟨_,GlobalFlow.exact_read.mpr
    ⟨of_decide_eq_true (GeneratorMeta.guarded seen),rfl⟩,rfl⟩) .done

end JsProof.Test262.RegExpDirectionalVar.BindingFlow
