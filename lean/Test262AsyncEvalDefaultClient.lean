import Test262AsyncEvalDefaultRead
import Test262ObjectValues

/-!
External clients always omit every argument. The constructor, count, message and all three Promise reactions are consumed from source. No eval binding, extra statement or alternative completion path is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight numberToken)
open AsyncEvalParams (Constructor)
open GeneratorMeta (ascii)

def target (f : Callable) : List Lexeme :=
  if f.form = .method then [.word "obj",.dot,.word "method",.lp,.rp]
  else [.word "f",.lp,.rp]

def expected : Tokens → Option (Constructor × Tokens)
  | ⟨.word "SyntaxError",_⟩ :: ts => some (.syntax,ts)
  | ⟨.word "TypeError",_⟩ :: ts => some (.type,ts)
  | ⟨.word "ReferenceError",_⟩ :: ts => some (.reference,ts)
  | _ => none

def label (f : Callable) : String :=
  if f.promise then "function body is not evaluated"
  else
    let subject := match f.form with
      | .method => if f.generator then "generator method" else "method"
      | .arrow => "arrow function"
      | _ => if f.generator then "generator function" else "function"
    subject ++ " body not evaluated"

def count (f : Callable) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "callCount",.comma] ts
  let (n,ts) ← numberToken ts
  guard (n ≤ 1000)
  return (n,← take [.comma,.str (ascii (label f)),.rp,.semi] ts)

def immediate (f : Callable) (ts : Tokens) : Option Program := do
  let (ctor,ts) ← expected (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let ts ← take ([.comma,.word "function",.lp,.rp,.lc] ++ target f ++
    [.semi,.rc,.rp,.semi]) ts
  let (n,[]) ← count f ts | none
  return ⟨f,ctor,n⟩

def arrow (ts : Tokens) : Option Tokens := do take [.arrow] (← tight ts)

def thenCall : List Lexeme := [.dot,.word "then",.lp]

def reactions (f : Callable) (ts : Tokens) : Option Program := do
  let ts ← arrow (← take (target f ++ thenCall ++ [.word "_"]) ts)
  let ts ← AsyncFromSync.start "throw" (← take [.lc] ts)
  let ts ← arrow (← take [.word "new",.word "Test262Error",.lp,
    .str (ascii "function should not be resolved"),.rp,.semi,.rc,.comma,.word "error"] ts)
  let (ctor,ts) ← expected (← take [.word "assert",.dot,.word "sameValue",.lp,.word "error",
    .dot,.word "constructor",.comma] ts)
  let ts ← arrow (← take ([.rp,.rp] ++ thenCall ++ [.lp,.rp]) ts)
  let (n,ts) ← count f (← take [.lc] ts)
  let [] ← take ([.rc,.comma,.word "$DONE",.rp] ++ thenCall ++
    [.word "$DONE",.comma,.word "$DONE",.rp,.semi]) ts | none
  return ⟨f,ctor,n⟩

def parse (promise : Bool) (ts : Tokens) : Option Program := do
  let (f,ts) ← callable ts
  guard (decide (f.promise = promise))
  if promise then reactions f ts else immediate f ts

end JsProof.Test262.AsyncEvalDefault
