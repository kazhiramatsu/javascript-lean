import FlowClassExecPrototype

/-! For an accessor, define the getter and register its body. For
    assignment, allocate a method object before Set and keep its identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

open StringFlags.FlagFlow (definePlan define_effect define_plan_iff)

def callback : Code ObjectId :=
  (allocate (proto RegExpIterator.functionPrototype)).bind fun i =>
  (assign StringFlags.prototype execKey (.object i)).bind fun _ => .done i

theorem callback_iff {i} :
    Runs machine callback h i t ↔
      ∃ w, h.allocate (proto RegExpIterator.functionPrototype) = (i,w) ∧
      Objects.Set StringScripts.getter w StringFlags.prototype execKey (.object i)
        (.object StringFlags.prototype) 3 (.normal true,t) := by
  have commit {j w} : Runs machine (assign StringFlags.prototype execKey (.object j)) w () t ↔
      Objects.Set StringScripts.getter w StringFlags.prototype execKey (.object j)
        (.object StringFlags.prototype) 3 (.normal true,t) :=
    (Flow.Linear.Commands.exact_run (assign_effect ..)).trans assigned
  rw [callback,Runs.bind_iff]
  constructor
  · rintro ⟨j,w,created,rest⟩
    obtain ⟨_,_,wrote,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨w,Option.some.inj (Flow.Linear.runs_iff.mp created),commit.mp wrote⟩
  rintro ⟨w,fresh,wrote⟩
  exact ⟨i,w,Flow.Linear.runs_iff.mpr (congrArg some fresh),.bind (commit.mpr wrote) .done⟩

def replacePlan : Change A → Plan (Handler A)
  | .getter =>
    (definePlan StringFlags.prototype execKey (.getter .error)).bind fun _ =>
      .read fun r => .done ⟨r,none⟩
  | .callback body =>
    (heapCell.embed callback).bind fun i => .read fun r => .done ⟨r,some (i,body)⟩

theorem replacement : Runs machine (replacePlan b) r y u ↔ Replaced r b y ∧ u = y.realm := by
  constructor
  · intro ok
    cases b with
    | getter =>
      obtain ⟨_,_,defined,rest⟩ := Runs.bind_iff.mp ok
      cases rest with
      | read last => cases last; exact ⟨.accessor (define_plan_iff.mp defined),rfl⟩
    | callback body =>
      obtain ⟨i,_,created,rest⟩ := Runs.bind_iff.mp ok
      obtain ⟨_,called,rfl⟩ := heapCell.frame.mp created
      obtain ⟨w,h,write⟩ := callback_iff.mp called
      have fresh := r.heap.allocate_fresh (proto RegExpIterator.functionPrototype)
      change r.heap.allocate _ = (i,w) at h
      rw [h] at fresh
      cases rest with
      | read last => cases last; exact ⟨.assign h fresh write,rfl⟩
  rintro ⟨ok,rfl⟩
  cases ok with
  | accessor defn => exact .bind (define_plan_iff.mpr defn) (.read .done)
  | assign allocated _ write =>
    exact .bind (heapCell.frame.mpr ⟨_,callback_iff.mpr ⟨_,allocated,write⟩,rfl⟩)
      (.read .done)

end JsProof.Test262.RegExpActions.ActionFlow
