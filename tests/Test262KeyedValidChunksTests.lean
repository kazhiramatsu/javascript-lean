import Test262KeyedValidChunks

/-!
Small structural controls for separators, order, source preservation
and the shape certificate with a literal raw field.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Chunks

#print axioms JsProof.Test262.KeyedValid.Chunks.nonempty
#print axioms JsProof.Test262.KeyedValid.Chunks.formattedAt
#print axioms JsProof.Test262.KeyedValid.Chunks.single
#print axioms JsProof.Test262.KeyedValid.Chunks.pair
#print axioms JsProof.Test262.KeyedValid.Chunks.passBoth

def left : Chunk true "const a=5;" :=
  single true _ (Compact.literal "const a=5;" (.decl ⟨"a",.data (.number (.ofNat 5))⟩)
    (by kernel_rfl)) (by kernel_rfl)

def middle : Chunk false "\n" :=
  single false _ (Compact.literal "" .gap (by kernel_rfl)) (by kernel_rfl)

def right : Chunk false "\nlet b;" :=
  single false _ (Compact.literal "let b;" (.decl ⟨"b",.data .undef⟩)
    (by kernel_rfl)) (by kernel_rfl)

def combined : Chunk true "const a=5;\n\nlet b;" :=
  pair _ _ _ _ left (pair _ _ _ "\n\nlet b;" middle right (by kernel_rfl)) (by kernel_rfl)

theorem line_order : combined.pieces.map Compact.Piece.raw = ["const a=5;","","let b;"] :=
  by kernel_rfl

theorem exact_spelling : Spells true ["const a=5;","","let b;"] "const a=5;\n\nlet b;" :=
  combined.source

theorem no_empty_tree : ¬ Spells true [] "" := fun h => nonempty h rfl

theorem need_line_feed : decide (concat "const a=5;" (start false "let b;") =
    "const a=5;let b;") = false := by kernel_rfl

theorem no_swapped_pair : decide (concat (start true "B") (start false "A") =
    "A\nB") = false := by kernel_rfl

#print axioms JsProof.Test262.KeyedValid.Chunks.exact_spelling

end Chunks
end JsProof.Test262.KeyedValid
