import Test262SmSuperDispatchForward

/-!
Read declaration, mutation and observation as separate actions. In particular a later class declaration does not redirect subsequent operations whose actual identifier still denotes an older class.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

abbrev lex := SmClassEval.lex
abbrev scheme := SmClassEval.scheme
abbrev piece := SmClassEval.piece

-- A missing parent denotes an explicit extends null. Missing target in
-- a throw test denotes a fresh anonymous class extends null {}.
inductive Action where
  | base (name : String) (value : Option Nat)
  | child (name : String) (parent : Option String) (form : Form)
  | change (child : String) (to : Option String)
  | expectType (name : Option String)
  | compare (name : String) (expected : Nat)
  deriving Lean.ToExpr

abbrev Program := List Action

def id := SmClassArrow.id

def number (t : Tokens) : Option (Nat × Tokens) := do
  let (x,t) ← numberToken t
  guard (x ≤ 2^53)
  pure (x,t)

def baseBody (x : String) (ts : Tokens) : Option (Action × Tokens) := do
  let t ← take [.word "constructor",.lp,.rp,.lc] ts
  if let some u := take [.word "this",.dot,.word "base",.eq] t then
    let (v,u) ← number u
    pure (.base x (some v),← take [.semi,.rc,.rc] u)
  else pure (.base x none,← take [.rc,.rc] t)

def parent : Tokens → Option (Option String × Tokens)
  | ⟨.word "null",_⟩::t => some (none,t)
  | t => do let (y,t) ← id t;pure (some y,t)

def classDecl (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← id ts
  if let some u := take [.lc] t then return ← baseBody x u
  let (y,t) ← parent (← take [.word "extends"] t)
  if let some u := take [.lc,.rc] t then return (.child x y .implicit,u)
  let t ← take [.lc,.word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,.semi,.rc,.rc] t
  pure (.child x y .explicit,t)

def setter (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← id (← take [.dot,.word "setPrototypeOf",.lp] ts)
  let t ← take [.comma] t
  if let some u := take [.word "Math",.dot,.word "sin",.rp,.semi] t then
    return (.change x none,u)
  let (y,t) ← id t
  pure (.change x (some y),← take [.rp,.semi] t)

def raises (ts : Tokens) : Option (Action × Tokens) := do
  let t ← take [.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← take [.arrow,.word "new"] (← tight t)
  if let some u := take [.word "class",.word "extends",.word "null",.lc,.rc] t then
    return (.expectType none,← take [.lp,.rp,.rp,.semi] u)
  let (x,t) ← id t
  pure (.expectType (some x),← take [.lp,.rp,.rp,.semi] t)

def inspect (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← id (← take [.lp,.word "new"] ts)
  let (n,t) ← number (← take [.lp,.rp,.dot,.word "base",.comma] t)
  pure (.compare x n,← take [.rp,.semi] t)

def read : Tokens → Option (Action × Tokens)
  | ⟨.word "class",_⟩::t => classDecl t
  | ⟨.word "Object",_⟩::t => setter t
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::t => raises t
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::t => inspect t
  | _ => none

def actions : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← read t
    pure (a::(← actions n t))

def parse (ts : Tokens) : Option Program := actions 32 ts

end JsProof.Test262.SmSuperDispatch
