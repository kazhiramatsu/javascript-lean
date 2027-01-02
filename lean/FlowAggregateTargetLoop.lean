import FlowAggregateTargetBuild
import FlowSeries

/-!
The live constructor persists across all iterations. Each call obtains
a fresh proxy and checks the actual parent of the result before the next
iteration. The proof retains both the intermediate heap at append and
the allocation lower bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
open ErrorRender (text noGetters)
open ErrorIdentity (seed Ready Target prototypeKey)
open ErrorBrandComposition (place place_iff)
open ErrorRenderComposition (normal normal_iff)
open AggregateFields (Store Message V ctor empty)
open AggregateTarget (Sites start target sites input custom post newId choose)
open GlobalVisibility (varKey)
variable {h t : Store} {i j : ObjectId} {v : V} {x : Option Nat}
  {vs ws : List V} {n expected : Nat}

open AggregateTarget (World Loop)
open Flow.PrototypeGraph (direct)
open ErrorCauseComposition (check check_iff)

def one (v : V) : Code Store Unit :=
  (construct none v).bind fun id =>
    check (normal (direct id)) (.object AggregateFields.p)

theorem one_iff (ok : World h none) : Trace (one v) h () t ↔
    t = post h v ∧ Objects.Lineage.direct t (newId h) =
      some (.normal (.object AggregateFields.p),t) := by
  rw [one,bind_iff]
  constructor
  · rintro ⟨id,u,made,seen⟩
    obtain ⟨rfl,rfl⟩ := (construct_iff ok).mp made
    rw [check_iff,normal_iff] at seen
    have actual := (constructed_parent ok made).1
    cases (unique seen actual).2
    exact ⟨rfl,parent_iff.mp seen⟩
  · rintro ⟨rfl,seen⟩
    exact ⟨_,_,constructed (AggregateTarget.construct ok v),
      check_iff.mpr (normal_iff.mpr (parent_iff.mpr seen))⟩

def loop (vs : List V) : Code Store Unit := Flow.Series.compile one vs

theorem append : Trace (loop (vs ++ ws)) h () t ↔
    ∃ mid, Trace (loop vs) h () mid ∧ Trace (loop ws) mid () t := Flow.Series.trace_append

theorem loop_iff (ok : World h none) : Trace (loop vs) h () t ↔ Loop h vs t := by
  induction vs generalizing h with
  | nil => exact ⟨fun path => by cases (done_iff.mp path).2; exact .done,
      fun ran => by cases ran; exact done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons head tail ih =>
    constructor
    · intro path
      obtain ⟨_,checked,rest⟩ := then_iff.mp path
      obtain ⟨rfl,reads⟩ := (one_iff ok).mp checked
      have made := AggregateTarget.construct ok head
      exact .next made reads ((ih made.world).mp rest)
    · intro run
      cases run with
      | next made reads rest =>
        exact then_iff.mpr ⟨_,(one_iff ok).mpr ⟨rfl,reads⟩,(ih made.world).mpr rest⟩

theorem preserves (ok : World h none) (path : Trace (loop vs) h () t) :
    World t none ∧ ErrorCause.Extension h t ∧ h.nodes.length + vs.length ≤ t.nodes.length := by
  have ran := (loop_iff ok).mp path
  refine ⟨?_,ran.progress⟩
  clear path
  induction ran with
  | done => exact ok
  | next made _ _ ih => exact ih made.world

theorem answers_iff (ok : World h none) :
    (∃ t, Trace (loop vs) h () t) ↔
      vs.all (fun v => decide (choose v = AggregateFields.p)) = true := by
  rw [AggregateTarget.loop_iff ok vs]
  exact exists_congr fun _ =>
    ⟨fun path => ⟨(loop_iff ok).mp path,(preserves ok path).1⟩,
     fun ran => (loop_iff ok).mpr ran.1⟩

end JsProof.Test262.AggregateTargetComposition
