import FlowVariableGlobalCompare
import FlowForInWalk

/-!
Each for-in key first writes the cursor. A matching key then writes
the marker. The next descriptor lookup sees those changes. The bound
of twelve is specific to the closed profile. Arbitrary well-linked
acyclic projected heaps have an existential budget instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableGlobalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap)
open Values (Text)
open GeneratorMeta (V key ascii num flag)
open FunctionResolutionComposition (fill fill_eq self self_eq write write_eq read_eq erase erase_eq)
open VariableGlobal (Reference Mode world global literal cursor marker attributes)
variable {p : VariableGlobal.Program} {mode : Mode} {g t : Object} {x : String}
  {h u : Heap Unit} {v : V} {name prop : Text}

open Flow.ForInLoop (walk Models Completed completed_iff walk_effect)
open VariableGlobal (changed writable Marked)
variable {k target : Text} {ks : List Text}

def advance (target k : Text) : Code Object Unit :=
  (Flow.Linear.modify fun g : Object => g.put cursor (attributes (.primitive (.text k)))).bind fun _ =>
    if k = target then Flow.Linear.modify fun g : Object => g.put marker (attributes (flag true))
    else .done ()

theorem advance_eq (target k g) : store (advance target k) g = some (changed target k g) := by
  rw [advance,store_prefix (modify_eq ..),changed]
  split <;> rfl

def visit (target k : Text) : Code (Heap Unit) Unit :=
  .read fun h => fetch (h.node 0) fun g =>
    insist (writable g cursor && writable g marker) <|
      (isolate g (advance target k)).bind fun pair =>
        .write (h.setNode 0 pair.2) (.done ())

theorem visit_models (target) : Models (visit target) (VariableGlobal.visit target) := by
  intro k h
  rw [visit,store_read,store_fetch,VariableGlobal.visit]
  apply continue_eq
  intro g
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_bind,isolate_eq,store_effect,advance_eq]
  rfl

theorem preserves (run : Trace (visit target k) h () u)
    (hit : k = target ∨ Marked h) : Marked u :=
  VariableGlobal.mark ((visit_models target k h).symm.trans (store_trace.mp run)) hit

theorem visible (ran : Completed (visit target) h (Objects.ForIn.start 0) ks u) (hit : target ∈ ks) :
    ks.Nodup ∧ Marked u :=
  VariableGlobal.visible ((completed_iff (visit_models _)).mp ran) hit

theorem ambient (node : h.node 0 = some g) (linked : h.Linked) (acyclic : h.Acyclic)
    (loop : writable g cursor = true) (test : writable g marker = true)
    (own : g.own (.string target) = some (attributes v)) :
    ∃ ks u, Completed (visit target) h (Objects.ForIn.start 0) ks u ∧ ks.Nodup ∧ target ∈ ks ∧
      ForInGuard.count g target ks = 1 ∧ Marked u := by
  obtain ⟨ks,u,walked,rest⟩ := VariableGlobal.ordinary_global node linked acyclic loop test own
  exact ⟨_,_,(completed_iff (visit_models _)).mpr walked,rest⟩

def enumerate (x : String) : Code (Heap Unit) (List Text) :=
  (isolate ({} : Object) (fill false [marker,cursor,key x])).bind fun setup =>
    .write (world setup.2) (walk (visit (ascii x)) 12 (Objects.ForIn.start 0))

theorem enumerate_eq (x h) :
    effect (enumerate x) h = VariableGlobal.iterate x := by
  rw [enumerate,sequence,isolate_eq,store_effect,fill_eq]
  exact walk_effect (visit_models _) ..

theorem enumerated_iff :
    (∃ t, Trace (enumerate x) (world {}) (VariableGlobal.keys x) t) ↔
      VariableGlobal.enumerated x = true := by
  rw [VariableGlobal.enumerated]
  constructor
  · rintro ⟨u,ok⟩
    rw [Trace,trace_iff,enumerate_eq] at ok
    rw [ok]
    exact decide_eq_true rfl
  · intro ok
    cases hit : VariableGlobal.iterate x with
    | none => rw [hit] at ok;cases ok
    | some q =>
      obtain ⟨keys,t⟩ := q
      rw [hit] at ok
      have same : keys = VariableGlobal.keys x := of_decide_eq_true ok
      subst keys
      exact ⟨_,trace_iff.mpr ((enumerate_eq ..).trans hit)⟩

theorem result (ran : Trace (enumerate x) (world {}) (VariableGlobal.keys x) u) :
    (VariableGlobal.keys x).Nodup ∧ Marked u := by
  rw [Trace,trace_iff,enumerate_eq] at ran
  exact VariableGlobal.visible (Objects.ForIn.sound ran) (.tail _ (.tail _ (.head _)))

end JsProof.Test262.VariableGlobalComposition
