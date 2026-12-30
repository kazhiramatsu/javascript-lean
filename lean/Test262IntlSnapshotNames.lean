import ObjectIntlSnapshotOptions

/-!
Descriptor requests shared by strict parsing and stateful evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSnapshot
open Values Objects


open Intl.Snapshot
abbrev Tests := List (String × Option String)

def proposals : Family → Tests
  | .list => [("locale",some "en-US"),("type",some "unit"),("style",some "short")]
  | .relative => [("locale",some "en-US"),("style",some "short"),("numeric",some "auto")]
  | .segmenter => [("locale",some "en-US"),("granularity",some "word"),("lineBreakStyle",none)]
end JsProof.Test262.IntlSnapshot
