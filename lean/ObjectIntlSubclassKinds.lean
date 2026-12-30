import ObjectIntlConstruction

/-!
The four services with ordinary prototype methods under comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
inductive Kind where
  | locale | list | relative | segmenter
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.service : Kind → Service
  | .locale => .locale
  | .list => .list
  | .relative => .relative
  | .segmenter => .segmenter

def Kind.property : Kind → String
  | .locale => "toString"
  | .segmenter => "segment"
  | _ => "format"

end JsProof.Objects.Intl.Subclass
