import FlowBufferSlotsTransfer

/-!
Bind the extracted getter once. The optional typeof assertion and
every invocation use that same object. A transplanted descriptor is
visible in the terminal heap, which the file-level record projects.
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


def borrow (k : Accessor) (q : Family) (ty : Bool) : Code World Unit :=
  (extractGetter k).bind fun id =>
    .read fun h =>
      Flow.Linear.require (ty = true → (hooks k).callable h id = true) <|
      .write (q.prepare h) <|
        (denials k id q.args).bind fun _ => placed k (position q)

theorem borrow_iff :
    Trace (borrow k q ty) (realm k q.slots false) () next ↔
      Denials k q ty ∧ next = finalHeap k q := by
  rw [Trace,Flow.VM.execution_iff,borrow,joined]
  constructor
  · rintro ⟨id,_,first,run⟩
    rw [getter_eq] at first
    cases first
    rw [Flow.Runs.read_iff,require_iff,Flow.Runs.write_iff,Flow.Runs.bind_iff] at run
    obtain ⟨ready,⟨⟩,_,all,last⟩ := run
    obtain ⟨each,rfl⟩ := denials_iff.mp (Flow.VM.execution_iff.mpr all)
    obtain ⟨copy,rfl⟩ := placement_iff.mp (Flow.VM.execution_iff.mpr last)
    exact ⟨⟨ready,each,copy⟩,rfl⟩
  · rintro ⟨⟨ready,each,copy⟩,rfl⟩
    exact ⟨_,_,getter_eq k q.slots,.read (require_iff.mpr ⟨ready,.write
      (Flow.Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp
        (denials_iff.mpr ⟨each,rfl⟩),Flow.VM.execution_iff.mp (placement_iff.mpr ⟨copy,rfl⟩)⟩)⟩)⟩

def attempts (k : Accessor) (q : Family) (ty : Bool) : Code Unit Record :=
  (isolate (realm k q.slots false) (borrow k q ty)).bind fun _ => .done (q.record ty)

theorem attempts_iff :
    Trace (attempts k q ty) () r () ↔ Denials k q ty ∧ r = q.record ty := by
  rw [Trace,Flow.VM.execution_iff,attempts,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,_⟩,⟨⟩,first,done⟩
    cases done
    exact ⟨(borrow_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp first).1)).1,rfl⟩
  · rintro ⟨yes,rfl⟩
    exact ⟨((),_),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
      (borrow_iff.mpr ⟨yes,rfl⟩),rfl⟩,.done⟩

end JsProof.Test262.BufferSlotsComposition
