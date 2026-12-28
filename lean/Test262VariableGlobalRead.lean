import Test262VariableGlobalLex
import Test262VariableGlobalProgram
import Test262VariableHoistRead

/-!
Both the computed name and the identifier are checked. The mismatch guards read their actual expected literals. The noStrict deletion branch requires non-short-circuit bitwise OR, evaluating both references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ForInGuard (testError ne)
open GeneratorMeta (key ascii)

def member (s : Values.Text) : List Lexeme :=
  [.word "this",.lb,.str s,.rb]

def identifier : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::ts => do
    guard (Realm.scriptIdentifier x)
    pure (x,ts)
  | _ => none

def leading := take [.word "if",.lp]

def failure (suffix : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← testError suffix (← take [.rp,.lc] ts)
  take [.rc] t

def guardFalse (expr suffix : List Lexeme) (ts : Tokens) : Option Tokens := do
  failure suffix (← take expr (← leading ts))

def alias (ts : Tokens) : Option Program := do
  let (s,ts) ← textToken (← take [.word "this",.lb] ts)
  let (v,ts) ← textToken (← take [.rb,.eq] ts)
  let (p,ts) ← textToken (← take (member s ++ [ne]) (← leading (← take [.semi] ts)))
  let ts ← failure ([.plus] ++ member s) ts
  let (x,ts) ← identifier (← leading ts)
  guard (s = ascii x)
  let (b,ts) ← textToken (← take [ne] ts)
  let [] ← take [.word "var",.word x,.semi] (← failure [.plus,.word x] ts) | none
  pure (.alias x v p b)

def deletion (ts : Tokens) : Option Program := do
  let (x,ts) ← identifier (← take [.word "delete",.lp] (← leading ts))
  let ts ← failure [] (← take [.rp] ts)
  let a := [Lexeme.word "delete",.lp,.word x,.rp]
  let b := [Lexeme.word "delete",.lp] ++ member (ascii x) ++ [.rp]
  let ts ← guardFalse b [] ts
  let (v,ts) ← textToken (← take [.word "var",.word x,.semi,.word "var",.word x,.eq] ts)
  let ts ← guardFalse (a ++ [bitOr] ++ b) [] (← take [.semi] ts)
  let (n,ts) ← textToken (← take [.lp,.word x,ne] (← leading ts))
  let (p,ts) ← textToken (← take ([.rp,bitOr,.lp] ++ member (ascii x) ++ [ne]) ts)
  let [] ← failure [] (← take [.rp] ts) | none
  pure (.deletion x v n p)

def numeric (ts : Tokens) : Option Program := do
  let ([tested],ts) ← VariableHoist.assertion ts | none
  let (x,ts) ← identifier (← take [.word "var"] ts)
  guard (tested = key x)
  let (n,ts) ← numberToken (← take [.eq] ts)
  let (expected,ts) ← numberToken (← take [.word x,ne] (← leading (← take [.semi] ts)))
  let [] ← failure [.plus,.word x] ts | none
  pure (.numeric x n expected)

def enumerationRead (ts : Tokens) : Option Program := do
  let (target,ts) ← textToken (← take [.word "var",.word "enumed",.semi,.word "for",.lp,
    .word "var",.word "__prop",.word "in",.word "this",.rp,.lc,
    .word "if",.lp,.word "__prop",.same] ts)
  let ts ← take [.rp,.word "enumed",.eq,.word "true",.semi,.rc] ts
  let ts ← guardFalse [.bang,.lp,.word "enumed",.rp] [] ts
  let (x,[⟨.semi,_⟩]) ← identifier (← take [.word "var"] ts) | none
  guard (target = ascii x)
  guard (x != "enumed" && x != "__prop")
  pure (.loop x)

def read (mode : Mode) (ts : Tokens) : Option Program := do
  let p ← alias ts <|> deletion ts <|> numeric ts <|> enumerationRead ts
  guard (family p = mode)
  pure p

theorem selected {mode ts p} (ok : read mode ts = some p) : family p = mode := by
  obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,same,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  exact ScopeEval.allowed same

end JsProof.Test262.VariableGlobal
