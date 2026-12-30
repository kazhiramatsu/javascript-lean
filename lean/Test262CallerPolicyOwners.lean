import Test262CallerPolicyInner

/-!
Declaration, expression and IIFE entry points. A line break following return is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

def beginThrow := [Lexeme.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]
def endThrow := [Lexeme.rc,.rp,.semi]
def strictStart := [directive,.semi]
def strictG := strictStart ++ call "gNonStrict"
def closure := [Lexeme.word "function",.lp,.rp,.lc]
def box := [Lexeme.word "var",.word "o",.eq,.lc,.rc,.semi]

def ret (used : Bool) (ts : Tokens) : Option Tokens := do
  if used then tight (← take [.word "return"] ts) else pure ts

def finalG (legacy : Bool) (ts : Tokens) (name := "gNonStrict") : Option Unit := do
  let ts ← take [.word "function",.word name,.lp,.rp,.lc] ts
  let ts ← ret true ts
  let tail := if legacy then [Lexeme.word name,.dot,.word "caller",.semi] else guardBody name
  let [] ← take (tail ++ [.rc]) ts | none
  pure ()

def inactive (ts : Tokens) : Option Program := do
  let ⟨.word name,_⟩::ts ← take [.word "function"] ts | none
  guard (name = "fn" ∨ name = "_15_3_5_1_gs")
  let [] ← take ([.lp,.rp,.lc,.rc] ++ beginThrow ++ [.word name,.dot,.word "caller",.semi] ++
    endThrow) ts | none
  pure ⟨.inactive name,none⟩

def named (name : String) (ts : Tokens) : Option (Head × Tokens) := do
  if let some ts := take [.word "function",.word name,.lp,.rp,.lc] ts then
    pure (.declaration,ts)
  else
    let ts ← take ([.word "var",.word name,.eq] ++ closure) ts
    pure (.variable,ts)

def closed (head : Head) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc] ts
  if head = .variable then finish ts else pure ts

def owner (name : String) (allowNew : Bool) (ts : Tokens) :
    Option (Head × Bool × Tokens) := do
  if let some ts := take beginThrow ts then
    let pre := if allowNew then take [.word "var",.word "obj",.eq,.word "new"] ts else none
    let ts ← take (.lp :: closure) (pre.getD ts)
    pure (.immediate,pre.isSome,ts)
  else
    let (head,ts) ← named name ts
    pure (head,false,ts)

def invokeOuter (name : String) (head : Head) (made allowNew : Bool) (ts : Tokens) :
    Option (Bool × Tokens) := do
  let ts ← closed head ts
  if head = .immediate then
    let arg : List Lexeme := if made then [] else [.lp,.rp]
    let ts ← take ([.rp] ++ arg ++ [.semi] ++ endThrow) ts
    pure (made,ts)
  else
    let ts ← take beginThrow ts
    let pre := if allowNew then take [.word "new"] ts else none
    let ts ← take (call name ++ endThrow) (pre.getD ts)
    pure (pre.isSome,ts)

def oneOwner (ts : Tokens) : Option Program := do
  let (head,made,ts) ← owner "f" true ts
  let ts ← take strictG ts
  let (made,ts) ← invokeOuter "f" head made true ts
  finalG false ts
  pure ⟨.active head made,none⟩

def insideOwner (explicit : Bool) (ts : Tokens) : Option (Head × Tokens) := do
  let body := if explicit then strictG else call "gNonStrict"
  if let some (head,ts) := named "f" ts then
    let ts ← closed head (← take body ts)
    let ts ← take (call "f") (← ret explicit ts)
    pure (head,ts)
  else
    let ts ← take ([.lp] ++ closure ++ body ++ [.rc,.rp,.lp,.rp,.semi]) (← ret explicit ts)
    pure (.immediate,ts)

def twoOwners (ts : Tokens) : Option Program := do
  let (outer,made,ts) ← owner "f1" false ts
  let prologue := take strictStart ts
  let explicit := prologue.isNone
  let (inner,ts) ← insideOwner explicit (prologue.getD ts)
  let (_,ts) ← invokeOuter "f1" outer made false ts
  finalG false ts
  pure ⟨.pair outer inner explicit,none⟩

def dynamicCall (ts : Tokens) : Option (Bool × Text × Tokens) := do
  let prefixNew := take [.word "new"] ts
  let (body,ts) ← textToken (← take [.word "Function",.lp] (prefixNew.getD ts))
  let ts ← take [.rp] ts
  pure (prefixNew.isSome,body,ts)

def constructed (ts : Tokens) : Option Program := do
  let (c,s,ts) ← dynamicCall (← take [.word "var",.word "f",.eq] ts)
  let ts ← take ([.semi] ++ beginThrow ++ call "f" ++ endThrow) ts
  finalG false ts
  pure ⟨.dynamic c,some s⟩

def evaluated (ts : Tokens) : Option Program := do
  let alias := take [.word "var",.word "my_eval",.eq,.word "eval",.semi] ts
  let fn := if alias.isSome then "my_eval" else "eval"
  let (s,ts) ← textToken (← take [.word fn,.lp] (alias.getD ts))
  finalG true (← take [.rp,.semi] ts)
  pure ⟨.evaluate alias.isSome,some s⟩

end JsProof.Test262.CallerPolicy
