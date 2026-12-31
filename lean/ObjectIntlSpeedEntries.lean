import ObjectIntlSpeedInput
import ObjectIntlTagOrderEntries

/-!
Each expected-data object has distinct non-index names. Object.entries
emits a fresh array of three pairs in insertion order, with exactly
the original values, whether strings or array references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Options (ascii)

structure Table (α : Type) where
  brief : α
  narrow : α
  full : α
  deriving Repr, Lean.ToExpr

def Table.select (t : Table α) : Width → α
  | .short => t.brief
  | .narrow => t.narrow
  | .long => t.full

def Table.fields (t : Table α) (f : α → Value) : Enumerate.Fields :=
  widths.map fun width => (ascii width.label,f (t.select width))

theorem Table.entries (t : Table α) (f : α → Value) : TagOrder.Entries (t.fields f) := by
  apply TagOrder.entries
  · rfl
  · change 3 ≤ Arrays.maxLength;decide

end JsProof.Objects.Intl.Speed
