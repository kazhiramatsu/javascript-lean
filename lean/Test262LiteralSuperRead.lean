import Test262LiteralSuperLayout

/-!
This reader checks the full parent and child method definitions, the exact invocation site and the final comparisons. It preserves parameter evaluation versus body evaluation and the concatenation around String(object) in the assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)

abbrev Tokens := Runtime.Tokens
def lex := LiteralMethod.lex

inductive Program where
  | shadow (generator parameter : Bool)
  | yieldCall (actual expected : Nat) (before after : Text)
  | getX (start : Nat) (pre expected : Text) (self parent : Nat)
  | setX (start v expected self parent : Nat)
  | call (pre : Text) (a : Nat) (x : Text) (b : Nat) (y : Text) (c : Nat) (z : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open LiteralMethod.Read (take star number text close whole same arrowless result)

def shadow (ts : Tokens) : Option Program := do
  let t := match ts with
    | ⟨.word "var",_⟩::⟨.word "obj",_⟩::⟨.semi,_⟩::t => t
    | _ => ts
  let (gen,t) := star (← take [.word "var",.word "obj",.eq,.lc] t)
  let name := if gen then "foo" else "method"
  let param := if gen then "a" else "x"
  let t ← take [.word name,.lp] t
  let (used,t) ← match t with
    | ⟨.rp,_⟩::t => do
      let t ← arrowless (← take [.lc] t)
      pure (false,← take [.word "super",.dot,.word "toString",.semi] t)
    | _ => do
      let t ← take [.word param,.eq,.word "super",.dot,.word "toString",.rp,.lc] t
      pure (true,← take [.word param,.semi] (← arrowless t))
  let t ← take [.rc,.rc,.semi,.word "obj",.dot,.word "toString",.eq,.word "null",.semi] t
  let t ← take [.word "obj",.dot,.word name,.lp,.rp] (← same t)
  let t ← if gen then take [.dot,.word "next",.lp,.rp,.dot,.word "value"] t else some t
  let t ← take [.comma,.word "Object",.dot,.word "prototype",.dot,.word "toString"] t
  whole (.shadow gen used) (← close t)

def object := take [.word "var",.word "object",.eq,.lc]

def link := take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "object",.comma,
  .word "proto",.rp,.semi]

def base := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "object",.rp]

def checkedText (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← text (← take [.comma] t)
  pure (s,← close t)

def slots (t : Tokens) : Option (Nat × Nat) := do
  let (a,t) ← result (← take [.word "object",.dot,.word "_x"] (← same t))
  let (b,t) ← result (← take [.dot,.word "_x"] (← base (← same t)))
  whole (a,b) t

def getter (start : Nat) (t : Tokens) : Option Program := do
  let t ← take [.word "get",.word "x",.lp,.rp,.lc] t
  let (s,t) ← text (← arrowless t)
  let t ← take [.plus,.word "this",.dot,.word "_x",.semi,.rc,.rc,.semi] t
  let t ← take [.word "get",.word "x",.lp,.rp,.lc] (← object t)
  let t ← take [.word "super",.dot,.word "x",.semi,.rc,.rc,.semi] (← arrowless t)
  let (x,t) ← checkedText (← take [.word "object",.dot,.word "x"] (← same (← link t)))
  let (a,b) ← slots t
  pure (.getX start s x a b)

def setter (start : Nat) (t : Tokens) : Option Program := do
  let signature := take [.word "set",.word "x",.lp,.word "v",.rp,.lc]
  let t ← arrowless (← signature t)
  let t ← take [.word "this",.dot,.word "_x",.eq,.word "v",.semi,.rc,.rc,.semi] t
  let t ← signature (← object t)
  let t ← take [.word "super",.dot,.word "x",.eq,.word "v",.semi,.rc,.rc,.semi] t
  let (v,t) ← number (← take [.word "object",.dot,.word "x",.eq] (← same (← link t)))
  let (x,t) ← result t
  let (a,b) ← slots t
  pure (.setX start v x a b)

def yielded (ts : Tokens) : Option Program := do
  let (v,t) ← number (← arrowless (← take [.rp,.lc] ts))
  let t ← take [.semi,.rc,.rc,.semi] t
  let t ← take [.star,.word "g",.lp,.rp,.lc,.word "yield"] (← object t)
  let ⟨.word "super",false⟩::t := t | none
  let t ← take [.dot,.word "method",.lp,.rp,.semi,.rc,.rc,.semi] t
  let t ← take [.word "object",.dot,.word "g",.lp,.rp] (← same (← link t))
  let (want,t) ← number (← take [.dot,.word "next",.lp,.rp,.dot,.word "value",.comma] t)
  let (a,t) ← text (← take [.comma] t)
  let (b,t) ← text (← take [.plus,.word "String",.lp,.word "object",.rp,.plus] t)
  whole (.yieldCall v want a b) (← take [.rp,.semi] t)

def assertion (t : Tokens) : Option (Nat × Text × Tokens) := do
  let (n,t) ← number (← take [.dot,.word "method",.lp] t)
  let (s,t) ← checkedText (← take [.rp] t)
  pure (n,s,t)

def methods (t : Tokens) : Option Program := do
  let (s,t) ← text (← arrowless (← take [.word "x",.rp,.lc] t))
  let t ← take [.plus,.word "x",.semi,.rc,.rc,.semi] t
  let t ← take [.word "method",.lp,.word "x",.rp,.lc] (← object t)
  let t ← take [.word "super",.dot,.word "method",.lp,.word "x",.rp,.semi,.rc,.rc,.semi] (← arrowless t)
  let (a,x,t) ← assertion (← take [.word "object"] (← same (← link t)))
  let (b,y,t) ← assertion (← take [.word "proto"] (← same t))
  let (c,z,t) ← assertion (← base (← same t))
  whole (.call s a x b y c z) t

def pair (t : Tokens) : Option Program := do
  match ← take [.word "var",.word "proto",.eq,.lc] t with
  | ⟨.word "_x",_⟩::⟨.colon,_⟩::⟨.number n,_⟩::⟨.comma,_⟩::t =>
    getter n t <|> setter n t
  | ⟨.word "method",_⟩::⟨.lp,_⟩::t => methods t <|> yielded t
  | _ => none

end Read

def parse (t : Tokens) : Option Program := Read.shadow t <|> Read.pair t

end JsProof.Test262.LiteralSuper
