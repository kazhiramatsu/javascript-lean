import FlowKeyedProbeComplete
import FlowKeyedTableInput
import FlowLinearQueryChecks

/-!
Compose destructive property checks in the same local realm. A
completed file may hide that final heap, but the following assertion
in the file starts from the exact heap the previous check produced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedProbe
open Values Objects Flow.Linear
open GeneratorMeta (World Probe V Store writeCheck deleteCheck TestedWrite TestedDelete
  Probed repack poisonCall)
open GeneratorMetaComposition (probe probe_eq inspect inspect_eq)
open KeyedGate (Trace)
variable {h t : World} {s z : GeneratorMeta.Store} {i : ObjectId} {k : Key}
  {q : Probe} {v : V} {d : Descriptor} {w c : Bool}


def trial (i : ObjectId) (k : Key) (q : Probe) : Code World Unit :=
  (probe i k q).bind fun _ => .done ()

theorem trial_iff (slots : h.slots = []) :
    Trace (trial i k q) h () t ↔ ∃ d, Probed h i k q d t := by
  rw [trial,KeyedSchedule.joined]
  constructor
  · rintro ⟨d,u,ran,last⟩
    cases (KeyedSchedule.finish.mp last).2
    exact ⟨d,(probe_iff (ordinary slots _)).mp ran⟩
  · rintro ⟨d,ok⟩
    exact ⟨d,t,probe_complete (ordinary slots _) ok,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

theorem next (slots : h.slots = []) (ran : Trace (trial i k q) h () t) :
    t.slots = [] := by
  obtain ⟨_,ok⟩ := (trial_iff slots).mp ran
  exact (roles_kept ok).trans slots

def discard {S A : Type} (s : S) (run : Code S A) : Query.Op Unit :=
  (isolate s run).bind fun _ => .done ()

theorem discard_iff {S A : Type} {s : S} {run : Code S A} :
    Query.eval (discard s run) = some () ↔ ∃ a t, Trace run s a t := by
  rw [discard,Query.bind,Query.run]
  cases hit : effect run s with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨a,t,ran⟩;cases hit.symm.trans (trace_iff.mp ran)
  | some out =>
    rcases out with ⟨a,t⟩
    exact ⟨fun _ => ⟨a,t,trace_iff.mpr hit⟩,fun _ => rfl⟩

theorem done_iff {S : Type} {s : S} {run : Code S Unit} :
    Query.eval (discard s run) = some () ↔ ∃ t, Trace run s () t :=
  discard_iff.trans ⟨fun ⟨⟨⟩,rest⟩ => rest,fun rest => ⟨(),rest⟩⟩

theorem then_iff {S : Type} {s t : S} {left right : Code S Unit} :
    Trace (left.bind fun _ => right) s () t ↔
      ∃ u, Trace left s () u ∧ Trace right u () t :=
  KeyedSchedule.joined.trans ⟨fun ⟨⟨⟩,rest⟩ => rest,fun rest => ⟨(),rest⟩⟩

theorem expect_iff {h : ObjectBox.World} :
    Query.eval (KeyedTableComposition.expect h i k v) = some () ↔ ClassBoxed.Data h i k v := by
  rw [KeyedTableComposition.expect_eq,KeyedTable.verify_iff]

theorem equal {x y : Option Unit} (iff : x = some () ↔ y = some ()) : x = y := by
  cases x <;> cases y
  · rfl
  · exact iff.mpr rfl
  · exact (iff.mp rfl).symm
  · rfl

end JsProof.Test262.KeyedProbe
