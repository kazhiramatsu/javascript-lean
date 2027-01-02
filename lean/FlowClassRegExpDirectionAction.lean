import FlowClassRegExpDirectionFetch

/-! Calling a stored pattern reuses its object and current lastIndex.
    A literal passed to a stored string's match is freshly allocated. -/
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

def action : Cell → Action → Code V
  | .input s,.matching p => send p s .matching
  | .pattern p x,.exec s => insist (Strings.allowed s) (exec x p.rule s)
  | _,_ => .blocked "incompatible receiver"

theorem action_iff {v a h r t} : Runs machine (action v a) h r t ↔ Invoked h v a r t := by
  constructor
  · intro ran
    rcases v with text|⟨p,x⟩ <;> rcases a with q|s
    · exact .matching (send_iff.mp ran)
    · cases ran
    · cases ran
    rw [action,insist] at ran
    cases eq : Strings.allowed s with
    | false => rw [eq] at ran; cases ran
    | true =>
      rw [ite_eq_left eq] at ran
      exact .exec (Strings.allowed_iff.mp eq) (exec_iff.mp ran)
  intro ran
  cases ran with
  | matching hit => exact send_iff.mpr hit
  | exec ok hit =>
    rw [action,insist,ite_eq_left (Strings.allowed_iff.mpr ok)]
    exact exec_iff.mpr hit

theorem action_exact {v a h r t} :
    invoke h v a = some (r,t) ↔ Invoked h v a r t := by
  refine ⟨invoked,?_⟩
  intro ran
  cases ran with
  | matching hit => exact exact_send.mpr hit
  | exec ok hit =>
    rw [invoke,ite_eq_left (Strings.allowed_iff.mpr ok)]
    exact exact_exec.mpr hit

def test (exactSlot : Bool) (extra : List Object) (name : String) (a : Action)
    (expected : Expected) : Command Unit :=
  (observe exactSlot name).bind fun v =>
    heap.embed ((action v a).bind fun r => inspectPlan extra r expected)

theorem test_iff {name a expected e g} :
    (∃ extra, Runs machine (test false extra name a expected) e () g) ↔
      Executed e name a expected g := by
  constructor
  · rintro ⟨extra,ran⟩
    obtain ⟨v,u,first,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨read,rfl⟩ := observe_iff.mp first
    obtain ⟨t,worked,rfl⟩ := heap.frame.mp next
    obtain ⟨r,w,called,seen⟩ := Runs.bind_iff.mp worked
    exact ⟨v,r,w,read,action_iff.mp called,inspect_iff.mp ⟨_,seen⟩,rfl⟩
  rintro ⟨v,r,t,read,invoked,seen,same⟩
  obtain ⟨extra,checked⟩ := inspect_iff.mpr seen
  refine ⟨extra,.bind (observe_iff.mpr ⟨read,rfl⟩) (heap.frame.mpr
    ⟨g.heap,.bind (action_iff.mpr invoked) checked,?_⟩)⟩
  change Env.mk g.heap e.cells = g
  rw [← same]

theorem test_exact {name a expected e g} :
    Runs machine (test true [] name a expected) e () g ↔
      execute e name a expected = some g := by
  rw [test,Runs.bind_iff,execute]
  constructor
  · rintro ⟨v,u,first,next⟩
    obtain ⟨read,rfl⟩ := observe_exact.mp first
    obtain ⟨t,worked,rfl⟩ := heap.frame.mp next
    obtain ⟨r,w,called,seen⟩ := Runs.bind_iff.mp worked
    have call := action_exact.mpr (action_iff.mp called)
    dsimp only [heap] at call
    rw [read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [call]
    dsimp only [Option.bind_some]
    rw [inspect_exact.mp seen]
    rfl
  intro hit
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨r,t⟩,called,next⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,seen,done⟩ := Assign.bind_some_iff.mp next
  cases done
  exact ⟨v,e,observe_exact.mpr ⟨read,rfl⟩,heap.frame.mpr
    ⟨w,.bind (action_iff.mpr (action_exact.mp called)) (inspect_exact.mpr seen),rfl⟩⟩

end JsProof.Test262.RegExpDirectionalVar.BindingFlow
