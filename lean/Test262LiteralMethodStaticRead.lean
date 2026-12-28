import Test262LiteralMethodSyntax

/-!
Readers with complete consumption. A setter call is made through assignment to the same key. Only the generator form permits a next request. A bare arrow creates but never calls the closure inside the class.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,t::ts => if t.lexeme = x then take xs ts else none
  | _,_ => none

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def number : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def text : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def close : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def result (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.comma] ts)
  pure (n,← close t)

def compareVar (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  result (← take [.word name] (← same ts))

def whole {α : Type} (a : α) : Tokens → Option α
  | [] => some a
  | _ => none

def star : Tokens → Bool × Tokens
  | ⟨.star,_⟩::t => (true,t)
  | t => (false,t)

def call (gen : Bool) (ts : Tokens) :=
  if gen then take [.dot,.word "next",.lp,.rp,.semi] ts else take [.semi] ts

def kindOf : Tokens → Option (Kind × Tokens)
  | ⟨.word "set",_⟩::t => do pure (.setter,← take [.word "accessor",.lp] t)
  | ts => do
    let (gen,t) := star ts
    pure (kind gen,← take [.word "method",.lp] t)

def staticOpen := take [.word "class",.word "C",.lc,.word "static",.lc,.lp]

def binding (t : Tokens) : Option StaticBody := do
  match ← staticOpen t with
  | ⟨.lc,_⟩::⟨.word "await",_⟩::t =>
    let (n,t) ← number (← take [.colon] t)
    whole (.literal n) (← take [.rc,.rp,.semi,.rc,.rc] t)
  | ⟨.lc,_⟩::t =>
    let (k,t) ← kindOf t
    let t ← take [.word "await",.rp,.lc,.rc,.rc,.rp,.semi,.rc,.rc] t
    whole (.binding k) t
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::t =>
    whole .arrow (← take [.lp,.lc,.word "await",.rc,.rp,.rp,.semi,.rc,.rc] t)
  | _ => none

def reference (n : Nat) (t : Tokens) : Option StaticBody := do
  let t ← take [.word "var",.word "fromParam",.comma,.word "fromBody",.semi] t
  let (k,t) ← kindOf (← take [.lc] (← staticOpen t))
  let t ← take [.word "x",.eq,.word "fromParam",.eq,.word "await",.rp,.lc] t
  let t ← take [.word "fromBody",.eq,.word "await",.semi,.rc,.rc,.rp,.dot,.word k.key] t
  let t ← if k == .setter then take [.eq,.word "undefined",.semi] t
     else do call (k == .generator) (← take [.lp,.rp] t)
  let (x,t) ← compareVar "fromParam" (← take [.rc,.rc] t)
  let (y,t) ← compareVar "fromBody" t
  whole (.reference k n x y) t

def awaitName (ts : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "var",.word "await",.eq] ts)
  let t ← take [.semi] t
  match t with
  | ⟨.lp,_⟩::t =>
    let t ← take [.word "function",.lp,.rp,.lc,.str (ascii "use strict"),.semi] t
    whole (.closure n) (← take [.lp,.lc,.word "await",.rc,.rp,.semi,.rc,.rp,.semi] t)
  | _ => pure (.staticBlock (← reference n t))

def shorthand (name : String) (ts : Tokens) : Option Program := do
  guard (name == "let" || name == "yield")
  let (n,t) ← number (← take [.word "var",.word name,.eq] ts)
  let t ← take [.semi,.word "var",.word "object",.eq,.lc,.word name,.rc,.semi] t
  match t with
  | [] => some (.shorthand name n none)
  | _ =>
    let (x,t) ← result (← take [.word "object",.dot,.word name] (← same t))
    whole (.shorthand name n (some x)) t

end Read

end JsProof.Test262.LiteralMethod
