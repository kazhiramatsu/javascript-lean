import JHeapObject
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

inductive Entry : T → Prop where
  | mk {k x} : Shape k x → Entry (pair k x)

inductive Contents : List T → Prop where
  | nil : Contents []
  | cons {p ps} : Entry p → Contents ps → Contents (p :: ps)

theorem Contents.all {xs : List T} (h : Contents xs) {p : T} (mem : p ∈ xs) : Entry p := by
  induction h with
  | nil => cases mem
  | cons cur _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact cur
    · exact ih tail

/-- Decompose the actual initial list without rebuilding a second heap.
    Every property list is checked before its entries are installed. -/
theorem initial_contents : Contents initialObjects := by
  apply Contents.cons
  · apply Entry.mk
    apply Shape.extensible
    apply Shape.strict
    apply Shape.native
    apply builtin_shape <;> decide +kernel
  iterate 42
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  iterate 2
    apply Contents.cons
    · apply Entry.mk
      apply builtin_shape <;> decide +kernel
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  iterate 2
    apply Contents.cons
    · apply Entry.mk
      apply Shape.set _ (.boxed _)
      apply builtin_shape <;> decide +kernel
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  iterate 2
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  apply Contents.cons
  · apply Entry.mk
    apply builtin_shape <;> decide +kernel
  apply Contents.cons
  · apply Entry.mk
    apply Shape.native
    apply builtin_shape <;> decide +kernel
  apply Contents.cons
  · apply Entry.mk
    apply Shape.set _ (.boxed _)
    apply builtin_shape <;> decide +kernel
  apply Contents.cons
  · apply Entry.mk
    apply builtin_shape <;> decide +kernel
  iterate 2
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  iterate 7
    apply Contents.cons
    · apply Entry.mk
      apply builtin_shape <;> decide +kernel
  iterate 7
    apply Contents.cons
    · apply Entry.mk
      apply Shape.native
      apply builtin_shape <;> decide +kernel
  apply Contents.cons
  · apply Entry.mk
    apply builtin_shape <;> decide +kernel
  exact Contents.nil

end JsProof.JSCert.Typed.Total.Heap
