import Test262AnnexLabelCheck
import Test262AsyncFromSyncSyntax

/-!
Complete non-directive Script. Require at least one label per chain. The restricted spelling label followed by zero or more decimal digits excludes reserved words. No lexical blocks, conditional declarations, expression bodies or Annex B.3.2 instantiation are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLabel
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)

def allowed (s : String) : Bool :=
  match bytes s with
  | 'l'::'a'::'b'::'e'::'l'::tail => tail.all Char.isDigit
  | _ => false

def labels : Tokens → Option (List String × Tokens)
  | ⟨.word name,_⟩::⟨.colon,_⟩::more => do
    guard (allowed name)
    let (next,t) ← labels more
    pure (name::next,t)
  | ts => some ([],ts)

def item (target : String) (ts : Tokens) : Option (List String × Tokens) := do
  let (chain,t) ← labels ts
  guard (!chain.isEmpty)
  let t ← take [.word "function",.word target,.lp,.rp,.lc,.rc] t
  pure (chain,t)

def parse (ts : Tokens) : Option Program := do
  let (g,t) ← item "g" ts
  let (f,[]) ← item "f" t | none
  pure ⟨g,f⟩

end JsProof.Test262.AnnexLabel
