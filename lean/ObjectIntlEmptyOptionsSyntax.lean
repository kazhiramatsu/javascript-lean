import ObjectIntlSnapshotOptions

/-!
Named intrinsic options shared by the reader and the property proofs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Snapshot (Family)
def internal := ["localeMatcher","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","style",
  "currency","currencyDisplay","useGrouping","type"]

inductive Poison where
  | fields (f : Family)
  | nested
  deriving Repr, DecidableEq, Lean.ToExpr

def Poison.names : Poison → List String
  | .fields .segmenter => ["localeMatcher","lineBreakStyle","granularity"]
  | .fields f => f.fields
  | .nested => internal


inductive Owner where
  | collator | number | dateTime
  deriving Repr, DecidableEq, Lean.ToExpr

def Owner.service : Owner → Service
  | .collator => .collator
  | .number => .number
  | .dateTime => .dateTime

def Owner.property : Owner → String
  | .collator => "sensitivity"
  | .number => "maximumFractionDigits"
  | .dateTime => "year"

end JsProof.Objects.Intl.EmptyOptions
