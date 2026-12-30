import Test262SmSuperAccessRealm
import Test262SmSuperDispatchChange
import Test262SmSuperDispatchForward
import ObjectDeleteSuper

/-!
Read both deletion programs, including the nested callback bodies, prototype changes, poisoned conversion and throwing delete trap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDelete
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)


abbrev lex := SmSuperSpread.lex
open SmSuperDispatch (number)

structure Claims where
  first : Nat
  unbound : Nat
  initialized : Nat
  detached : Nat
  deriving Lean.ToExpr

inductive Program where
  | element (base first last : String) (claims : Claims)
  | properties (base first last : String) (assigned observed : Nat) (poison : Text)
  deriving Lean.ToExpr

def ctor (t : Tokens) := take [.word "constructor",.lp,.rp,.lc] t
def superCall (t : Tokens) := do finish (← take [.word "super",.lp,.rp] t)
def method (x : String) := take [.word x,.lp,.rp,.lc]
def setNull (c : String) (t : Tokens) := do
  finish (← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word c,.dot,.word "prototype",
    .comma,.word "null",.rp] t)
def thrown (expr : List Lexeme) (t : Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] t
  finish (← take ([Lexeme.arrow] ++ expr ++ [Lexeme.rp]) (← tight t))
def same (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t
def endCheck (t : Tokens) := do finish (← take [.rp] t)
def closureEnd (t : Tokens) := do
  let t ← take [.word "return"] t
  take [.rc,.rc] (← finish (← take [.lc,.rc] (← tight t)))
def extend (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let (y,t) ← cls (← take [.word "class"] ts)
  guard (x != y)
  pure (y,← ctor (← take [.word "extends",.word x,.lc] t))

def fresh (c : String) : Bool := !(["d","thing1","thing2","saved","sideEffect","key"].contains c)

def effect (t : Tokens) := do finish (← take [.word "let",.word "sideEffect",.eq,.number 0] t)
def check (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "sideEffect",.comma] (← same t))
  pure (n,← endCheck t)

def poisoned (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "key",.eq,.lc] (← effect ts)
  let t ← take [.word "sideEffect"] (← method "toString" t)
  let t ← take [.word "return"] (← finish (← take [.increment] (← tight t)))
  finish (← take [.rc,.rc] (← finish (← take [.str []] (← tight t))))

def byKey (t : Tokens) := do
  check (← thrown [.word "delete",.word "super",.lb,.word "key",.rb] t)

def newCall (x : String) (t : Tokens) := do finish (← take [.word "new",.word x,.lp,.rp] t)
def firstNew (x : String) (t : Tokens) := do newCall x (← take [.word "var",.word "d",.eq] t)
def deleteElement (t : Tokens) := do
  finish (← take [.word "d",.dot,.word "testDeleteElem",.lp,.rp] t)

def element (a b : String) (ts : Tokens) : Option Program := do
  let (one,t) ← byKey (← poisoned (← method "testDeleteElem" ts))
  let (c,t) ← extend a (← take [.rc,.rc] t)
  guard (fresh c && c != b)
  let (two,t) ← byKey (← poisoned t)
  let (three,t) ← byKey (← superCall t)
  let (four,t) ← byKey (← setNull c t)
  let [] ← newCall c (← deleteElement (← firstNew b (← closureEnd t))) | none
  pure (.element a b c ⟨one,two,three,four⟩)

def del (name : String) : List Lexeme := [.word "delete",.word "super",.dot,.word name]

def go (x name : String) (ts : Tokens) : Option Tokens := do
  let t ← method "go" (← take [.word "var",.word x,.eq,.lc] ts)
  finish (← take [.rc,.rc] (← finish (← take (del name) t)))

def replace (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "thing2",.comma,.word "new",
    .word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "deleteProperty",.lp] ts
  let (_,t) ← cls t
  let t ← take [.rp,.lc,.word "throw"] t
  let (msg,t) ← textToken (← tight t)
  pure (msg,← finish (← take [.rc,.rc,.rp,.rp] (← finish t)))

def props (a b : String) (ts : Tokens) : Option Program := do
  let t ← finish (← take (del "prop") (← method "testDeleteProp" ts))
  let t ← effect (← method "testDeleteElem" (← take [.rc] t))
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] t
  let (n,t) ← number (← take [.arrow,.word "delete",.word "super",.lb,.word "sideEffect",.eq]
    (← tight t))
  let (expected,t) ← check (← finish (← take [.rb,.rp] t))
  let t ← firstNew b (← take [.rc,.rc] t)
  let t ← deleteElement (← thrown [.word "d",.dot,.word "testDeleteProp",.lp,.rp] t)
  let saved := [Lexeme.word "Object",.dot,.word "prototype",.dot,.word "toString"]
  let t ← finish (← take ([Lexeme.word "let",.word "saved",.eq] ++ saved) (← go "thing1" "toString" t))
  let call := fun x => thrown [.word x,.dot,.word "go",.lp,.rp]
  let t ← endCheck (← take (saved ++ [Lexeme.comma,.word "saved"]) (← same (← call "thing1" t)))
  let (msg,t) ← replace (← go "thing2" "prop" t)
  let (c,t) ← extend a (← call "thing2" t)
  guard (fresh c && c != b)
  let t ← thrown (del "prop") (← setNull c t)
  let t ← thrown (del "prop") (← superCall t)
  let [] ← newCall c (← closureEnd t) | none
  pure (.properties a b c n expected msg)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← cls (← take [.word "class"] ts)
  let (b,t) ← extend a (← take [.rc,.rc] (← ctor (← take [.lc] t)))
  guard (fresh a && fresh b)
  let t ← take [.rc] (← superCall t)
  if (method "testDeleteProp" t).isSome then props a b t else element a b t

end JsProof.Test262.SmSuperDelete
