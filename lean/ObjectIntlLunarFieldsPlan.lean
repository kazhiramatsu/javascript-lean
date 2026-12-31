import ObjectIntlLunarFieldsAnchor

/-!
Typed observations retained by the snapshot-helper reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
structure Input where
  year : Year
  expect : Fields
  deriving Repr, Lean.ToExpr

inductive Query where
  | single (one : Input)
  | range (left right : Input)
  deriving Repr, Lean.ToExpr

def Query.isRange : Query → Bool
  | .single _ => false
  | .range _ _ => true

end JsProof.Objects.Intl.LunarFields
