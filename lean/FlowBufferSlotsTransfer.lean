import FlowBufferSlotsGetter

/-!
The descriptor write is required to succeed in either syntactic
position. Only the separate read can satisfy the TypeError check. Its
heap retains both the new accessor and the original receiver's slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}
variable {world next : World} {raw : Objects.Value} {xs ys : List Objects.Value}


def commit (k : Accessor) : Code World Unit :=
  (demandObject (.action (transplant k) "defineProperties")).bind fun id =>
    Flow.Linear.require (id = 4) (.done ())

theorem commit_eq (k : Accessor) (b : Option Slots) :
    effect (commit k) (described k b) = some ((),installed k b) := by
  rw [commit,Flow.Linear.sequence,demandObject,Flow.Linear.sequence,Flow.Linear.action,copied]
  rfl

def placed (k : Accessor) : Install → Code World Unit
  | .absent => .done ()
  | .inside => protect ((commit k).bind fun _ => property k 4)
  | .outside => (commit k).bind fun _ => protect (property k 4)

theorem inserted (k : Accessor) (b : Option Slots) {whereAt : Install}
    (present : whereAt ≠ .absent) :
    effect (placed k whereAt) (described k b) =
      effect (protect (property k 4)) (installed k b) := by
  cases whereAt with
  | absent => exact False.elim (present rfl)
  | inside => rw [placed,protect,Flow.Linear.sequence,Flow.Linear.sequence,commit_eq,protect,Flow.Linear.sequence];rfl
  | outside => rw [placed,Flow.Linear.sequence,commit_eq];rfl

theorem inserted_iff {b : Option Slots} {whereAt : Install} (present : whereAt ≠ .absent) :
    Trace (placed k whereAt) (described k b) () next ↔
      matchesBrand k b = false ∧ next = installed k b := by
  rw [Trace,trace_iff,inserted _ _ present,protect,Flow.Linear.sequence,property,
    Flow.Linear.action,(after_copy k b).2.2,← rejected]
  cases inspect k b <;> simp [effect,Bind.bind,Option.bind,eq_comm]

theorem after_install {b : Option Slots} {whereAt : Install} (present : whereAt ≠ .absent)
    (run : Trace (placed k whereAt) (described k b) () next) :
    Properties.DefinesMany (hooks k) (packet k (described k b)) 2 4 6
      (.normal (.object 4),next) ∧ next.extra = b ∧
      Get (dispatch k) next 4 k.key (.object 4) 2 (.typeError,next) := by
  obtain ⟨bad,rfl⟩ := (inserted_iff present).mp run
  exact ⟨(after_copy k b).1,rfl,get_iff.mpr (copy_fails_at_get bad).2.1⟩

def position : Family → Install
  | .buffer _ insert => insert
  | _ => .absent

def finalHeap (k : Accessor) (q : Family) :=
  if q.copies then installed k q.slots else q.prepare (described k q.slots)

theorem placement_iff :
    Trace (placed k (position q)) (q.prepare (described k q.slots)) () next ↔
      (q.copies = true → matchesBrand k q.slots = false) ∧ next = finalHeap k q := by
  cases q with
  | buffer shared mode =>
    cases mode with
    | inside | outside =>
      dsimp only [position,Family.prepare]
      rw [inserted_iff (by decide)]
      exact and_congr ⟨fun h _ => h,fun h => h rfl⟩ Iff.rfl
    | absent =>
      dsimp only [position,placed]
      rw [Trace,Flow.VM.execution_iff,Flow.Runs.done_iff,and_iff_right rfl]
      exact ⟨fun h => ⟨(fun bad => by cases bad),h.symm⟩,fun h => h.2.symm⟩
  | _ =>
    dsimp only [position,placed]
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.done_iff,and_iff_right rfl]
    exact ⟨fun h => ⟨(fun bad => by cases bad),h.symm⟩,fun h => h.2.symm⟩

end JsProof.Test262.BufferSlotsComposition
