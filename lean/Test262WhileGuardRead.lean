import Test262WhileGuardCheck
import Test262ForInGuardLex
import Test262CompletionsOuter

/-!
Consume the entire Script. Only the assignment trials share their var slot across iterations. No accepted function body can call a getter or evaluate user code when a guard is tested.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileGuard
open JsProof.Test262.Runtime (Tokens)
open WhileLoop (Order)
open ForOf (Scalar)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
open ForInGuard (ne testError)

def lex := ForInGuard.lex

def verified (name : String) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.word "if",.lp,.word name,ne] ts)
  let ts ← testError [] (← take [.rp,.lc] ts)
  pure (v,← take [.rc] ts)

def readLoop {A B : Type} (guardExpr : Tokens → Option (A × Tokens))
    (body : Tokens → Option (B × Tokens)) (ts : Tokens) :
    Option (Order × A × B × Tokens) := do
  if let some ts := take [.word "do"] ts then
    let (b,ts) ← body ts
    let (g,ts) ← guardExpr (← take [.word "while",.lp] ts)
    pure (.post,g,b,← take [.rp,.semi] ts)
  else
    let (g,ts) ← guardExpr (← take [.word "while",.lp] ts)
    let (b,ts) ← body (← take [.rp] ts)
    let ts := (take [.semi] ts).getD ts
    pure (.pre,g,b,ts)

def plain (ts : Tokens) : Option (Work × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.word "__in__do",.eq] ts)
  pure (.assign v,← take [.semi] ts)

def trials : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (order,v,body,ts) ← readLoop Completions.literal plain ts
    let (expected,ts) ← verified "__in__do" ts
    pure (⟨order,.literal v,body,expected⟩ :: (← trials n ts))

def simple (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__in__do",.semi] ts
  let first::rest ← trials ts.length ts | none
  pure ⟨.undef,first,rest⟩

def named (ts : Tokens) : Option (Guard × Tokens) := do
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc,.rc] ts
  pure (.function,ts)

def inspect (ts : Tokens) : Option (Work × Tokens) := do
  let ts ← take [.lc,.word "if",.lp,.word "typeof",.lp,.word "f",.rp,.same,
      .str (ascii "function"),.rp,.lc,.word "check",.eq,.minus,.number 1,.semi,
      .word "break",.semi,.rc,.word "else",.lc,.word "check",.eq,.number 1,.semi,
      .word "break",.semi,.rc,.rc] ts
  pure (.typeofName,ts)

def objectLiteral (ts : Tokens) : Option (Guard × Tokens) := do
  pure (.object,← take [.lc,.rc] ts)

def returning (ts : Tokens) : Option (Guard × Tokens) := do
  let ts ← take [.word "function",.word "__func",.lp,.rp,.lc,.word "return"] ts
  let (v,ts) ← Completions.literal (← tight ts)
  let ts ← take [.semi,.rc] ts
  if let some ts := take [.lp,.rp] ts then pure (.invoke v,ts)
  else pure (.function,ts)

def declaring (name : String) (conditional : Bool) (ts : Tokens) :
    Option (Work × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.lc,.word "var",.word name,.eq] ts)
  let ts ← take [.semi] ts
  let ts ← if conditional then take [.word "if",.lp,.word name,.rp] ts else pure ts
  pure (.declare v conditional,← take [.word "break",.semi,.rc] ts)

def single (name : String) (initial : Scalar) (g : Tokens → Option (Guard × Tokens))
    (w : Tokens → Option (Work × Tokens)) (ts : Tokens) : Option Program := do
  let (order,guardExpr,body,ts) ← readLoop g w ts
  let (expected,[]) ← verified name ts | none
  pure ⟨initial,⟨order,guardExpr,body,expected⟩,[]⟩

def hiddenName (ts : Tokens) : Option Program := do
  let (v,ts) ← Completions.literal (← take [.word "var",.word "check",.eq] ts)
  single "check" v named inspect (← take [.semi] ts)

def parse (ts : Tokens) : Option Program :=
  simple ts <|> hiddenName ts <|>
  single "__in__do" .undef objectLiteral (declaring "__in__do" true) ts <|>
  single "__reached" .undef returning (declaring "__reached" false) ts

end JsProof.Test262.WhileGuard
