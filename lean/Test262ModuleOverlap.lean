import Test262ModuleOverlapQueue
import Test262ModuleOverlapRelease

/-!
The root has no top-level await. The shared gate stays pending even
when the third, independent graph finishes. Preserve the two ranks,
release both parents on the same turn, then inspect the resulting log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.ModuleOverlap
open Values
open Modules (File)
open ModuleAncestors (State sequence Gathers)

def check (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some l := layout p | return false
  let some s := build p | return false
  let some t := release p l s | return false
  return ModuleSourceBinding.unique files && valid p l && entered p l s &&
    ready p l s t && decide (p.root.expected = [.text l.first,.text l.second])

structure Verified (files : List File) (p : Program) (l : Layout) (s : Stages) (t : State) : Prop where
  parsed : Read.Reads files p
  names : ModuleSourceBinding.unique files = true
  bindings : Linked p l
  scheduler : Released p l s t
  checked : p.root.expected = [.text l.first,.text l.second]
  timing : ∀ c, Queue.trace c =
    some [.launch,.middle,.right,.release,.ancestors,.join,.observe]

def Pass (files : List File) := ∃ p l s t, Verified files p l s t

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases read : Read.decode files with
  | none => rw [read] at ok; contradiction
  | some p =>
    simp only [read] at ok
    cases found : layout p with
    | none => rw [found] at ok; contradiction
    | some l =>
      simp only [found] at ok
      cases plan : build p with
      | none => rw [plan] at ok; contradiction
      | some s =>
        simp only [plan] at ok
        cases turns : release p l s with
        | none => rw [turns] at ok; contradiction
        | some t =>
          rw [turns] at ok
          change (_ && _ && _ && ready p l s t &&
            decide (p.root.expected = [.text l.first,.text l.second])) = true at ok
          simp only [Bool.and_eq_true,decide_eq_true_eq,ready] at ok
          obtain ⟨⟨⟨⟨names,graph⟩,phase⟩,counts⟩,expected⟩ := ok
          exact ⟨p,l,s,t,Read.decoded read,names,linked graph,
            ⟨progressed (built plan) phase,ModuleAncestors.gathered turns,counts⟩,
            expected,Queue.protocol⟩

theorem Verified.all_logs {files p l s t} (v : Verified files p l s t) {r u}
    (walk : Traversals p r)
    (unblock : Gathers (graph p r) r.right.waiting ((graph p r).parents l.gate) u) :
    events p (sequence (graph p r) u) = some {entries := some p.root.expected} := by
  rw [v.scheduler.all_turns walk unblock,v.checked]
  exact v.bindings.effects

theorem Verified.completed {files p l s t} (v : Verified files p l s t) (c : Queue.Choices) :
    Queue.trace c = some [.launch,.middle,.right,.release,.ancestors,.join,.observe] ∧
    events p (sequence (graph p s) t) = some {entries := some p.root.expected} :=
  ⟨v.timing c,v.all_logs v.scheduler.ranks.steps v.scheduler.step⟩

end JsProof.Test262.ModuleOverlap
