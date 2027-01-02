import JModelSeries
import JModelArrayRangeWalk
import JModelArrayUpdateTrace

/-!
A successful list can be split at any occurrence, including repeated
equal actions. Permission at every label is the corresponding VM program
on the actual input and output heaps. Dense copies read before creation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArrayActions
open Flow
variable {H A : Type} {rel : H → A → H → Prop} {initial final : H}
  {xs ys : List A} {act : A}

theorem occurrence :
    Series.Path rel initial (xs ++ act :: ys) final ↔
      ∃ h t, Series.Path rel initial xs h ∧ rel h act t ∧ Series.Path rel t ys final := by
  rw [Series.split]
  constructor
  · rintro ⟨h,pre,rest⟩
    obtain ⟨t,hit,post⟩ := Series.cons.mp rest
    exact ⟨h,t,pre,hit,post⟩
  · exact fun ⟨h,t,pre,hit,post⟩ => ⟨h,pre,Series.cons.mpr ⟨t,hit,post⟩⟩

variable {S : Type} {h t : Objects.Heap S}
  {r : Objects.ArrayRange.Ops S} {e : Objects.ArrayEdit.Ops S}

def Move (ops : Objects.ArrayRange.Ops S) (h : Objects.Heap S)
    (a : Objects.ArrayRange.Action) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion (VM.start (RangeSchedule.action (ArrayMethods.range ops) a) h)
    (VM.start (.done (.normal ())) t)

theorem move_iff {a} : Move r h a t ↔ Objects.ArrayRange.Action.perform r h a = some (.normal (),t) :=
  Effect.Implements.trace (RangeSchedule.action_iff (ArrayMethods.range_ok _) _)

theorem range_iff {jobs} :
    RangeWalk.Run r h jobs (.normal (),t) ↔ Series.Path (Move r) h jobs t := by
  rw [RangeWalk.run_iff]
  refine Series.by_steps (rel := fun a plan b => Objects.ArrayRange.Steps r a plan (.normal (),b)) ?_ ?_
  · intros; constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .done
  · intros; constructor
    · intro ok
      cases ok with
      | more head tail => exact ⟨_,move_iff.mpr head,tail⟩
    · exact fun ⟨_,head,tail⟩ => .more (move_iff.mp head) tail

theorem dense {i target k j} (ok : Move r h (.dense i target k j) t) :
    ∃ x u, r.edit.base.get h i (Objects.Assign.indexKey k) = some (.normal x,u) ∧
      r.edit.create u target j x = some (.normal (),t) := by
  obtain ⟨⟨status,u⟩,read,last⟩ := Objects.Assign.bind_some_iff.mp (move_iff.mp ok)
  cases status with
  | normal x => exact ⟨x,u,read,last⟩
  | _ => cases last

def Change (ops : Objects.ArrayEdit.Ops S) (h : Objects.Heap S)
    (a : Objects.ArrayEdit.Action) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion (VM.start (EditSchedule.action (ArrayMethods.edit ops) a) h)
    (VM.start (.done (.normal ())) t)

theorem change_iff {a} : Change e h a t ↔ Objects.ArrayEdit.Action.perform e h a = some (.normal (),t) :=
  Effect.Implements.trace (EditSchedule.action_iff (ArrayMethods.edit_ok _) _)

theorem changes {jobs tr} (run : Objects.ArrayEdit.Steps e h jobs tr) (ok : tr.result = .normal ()) :
    Series.Path (Change e) h jobs tr.heap := by
  induction run with
  | done => exact Series.empty.mpr rfl
  | more hit _ ih => exact Series.cons.mpr ⟨_,change_iff.mpr hit,ih ok⟩
  | typeError | thrown => cases ok

theorem edit_iff {jobs} :
    UpdateTrace.Walk e h jobs ⟨.normal (),t,jobs⟩ ↔ Series.Path (Change e) h jobs t := by
  rw [UpdateTrace.walk_iff]
  constructor
  · exact fun ok => changes ok rfl
  · intro path
    induction jobs generalizing h with
    | nil => cases Series.empty.mp path; exact .done
    | cons a jobs ih =>
      obtain ⟨live,hit,tail⟩ := Series.cons.mp path
      exact .more (change_iff.mp hit) (ih tail)

end JsProof.JSCert.Registered.ArrayActions
