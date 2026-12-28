import Test262LiteralKeysSyntax

/-!
The reader distinguishes a yield expression inside a generator from an identifier reference in an enclosing non-strict scope. Line breaks after yield with an operand, throw and return are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text)
namespace Read
open LiteralMethod.Read (take number result same close whole arrowless star)
def string := LiteralMethod.Read.text

def textEnd (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.comma] t)
  pure (s,← close t)

def request := take [.word "iter",.dot,.word "next",.lp]

def send (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← request t)
  pure (s,← take [.rp,.semi] t)

def method (t : Tokens) : Option (Bool × Tokens) := do
  let (gen,t) := star t
  let t ← take [.lb,.word "yield",.rb,.lp,.rp,.lc,.rc,.rc,.semi] t
  pure (gen,t)

def own (negative : Bool) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.lp] t
  let t ← if negative then take [.bang] t else some t
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",.dot,
    .word "call",.lp,.word "obj",.comma] t
  let (s,t) ← string t
  pure (s,← close (← take [.rp] t))

def resumed (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "obj",.eq,.word "null",.semi,.word "var",.word "yield",.eq] t
  let (outer,t) ← string t
  let t ← take [.semi,.word "var",.word "iter",.eq,.lp,.word "function",.star,.lp,.rp,.lc,
    .word "obj",.eq,.lc] t
  let (gen,t) ← method t
  let t ← take [.rc,.rp,.lp,.rp,.semi] t
  let t ← take [.rp,.semi] (← request t)
  let t ← close (← take [.word "obj",.comma,.word "null"] (← same t))
  let (sent,t) ← send t
  let (absent,t) ← own true t
  let (label,t) ← own false t
  whole (.resume gen outer sent absent label) t

def pair (target : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "get",.lb,.word "yield",.rb,.lp,.rp,.lc] t
  let (value,t) ← string (← arrowless t)
  let t ← take [.semi,.rc,.comma,.word "set",.lb,.word "yield",.rb,.lp,.word "param",.rp,.lc] t
  pure (value,← take [.word target,.eq,.word "param",.semi,.rc,.rc,.semi] t)

def usePair (gen : Bool) (name first second read : Text) (t : Tokens) : Option Program := do
  let f1 := if gen then "first" else "y"
  let f2 := if gen then "second" else "y"
  let (expected,t) ← textEnd (← take [.word "obj",.dot,.word f1] (← same t))
  let (v,t) ← string (← take [.word "obj",.dot,.word f2,.eq] t)
  let (last,t) ← textEnd (← take [.word "yieldSet"] (← same (← take [.semi] t)))
  whole (.accessor name first second (GeneratorMeta.ascii f1) (GeneratorMeta.ascii f2)
    read expected v last gen) t

def accessorGen (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "yieldSet",.comma,.word "obj",.comma,.word "iter",.semi,
    .word "function",.star,.word "g",.lp,.rp,.lc,.word "obj",.eq,.lc] t
  let (read,t) ← pair "yieldSet" t
  let t ← take [.rc,.word "iter",.eq,.word "g",.lp,.rp,.semi] t
  let (first,t) ← send (← take [.rp,.semi] (← request t))
  let (second,t) ← send t
  usePair true [] first second read t

def bound (t : Tokens) : Option Program := do
  let (name,t) ← string (← take [.word "var",.word "yield",.eq] t)
  match ← take [.semi,.word "var"] t with
  | ⟨.word "obj",_⟩::t =>
    let (gen,t) ← method (← take [.eq,.lc] t)
    let (label,t) ← own false t
    whole (.binding gen name label) t
  | ⟨.word "yieldSet",_⟩::t =>
    let (read,t) ← pair "yieldSet" (← take [.semi,.word "var",.word "obj",.eq,.lc] t)
    usePair false name [] [] read t
  | _ => none

def noLine : Tokens → Option Tokens
  | ⟨k,false⟩::t => some (⟨k,false⟩::t)
  | _ => none

def abrupt (t : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.lp,.lc] t
  let (gen,t) := star t
  let t ← take [.lb,.lp,.word "function",.lp,.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.lp,.rp,.rp,.rb] (← noLine t)
  let t ← take [.lp,.rp,.lc,.rc,.rc,.rp,.semi,.rc] t
  whole (.raised gen) (← close t)

def observed (t : Tokens) : Option (Nat × Tokens) := do
  result (← take [.rp,.dot,.word "value"] (← request (← same t)))

def yielding (t : Tokens) : Option Program := do
  let t ← take [.word "function",.star,.word "g",.lp,.rp,.lc,.word "let",.word "o",.eq,.lc,
      .lb,.word "yield"] t
  let (a,t) ← number (← noLine t)
  let (b,t) ← number (← take [.rb,.colon] t)
  let (d,t) ← string (← take [.comma,.word "a",.colon] t)
  let (c,t) ← number (← noLine (← take [.rc,.semi,.word "yield"] t))
  let t ← take [.word "o",.semi,.rc,.word "let",.word "iter",.eq,.word "g",.lp,.rp,.semi]
    (← arrowless (← take [.semi] t))
  let (x,t) ← observed t
  let (y,t) ← observed t
  let t ← take [.word "let",.word "outcome",.eq] t
  let t ← take [.rp,.dot,.word "value",.semi] (← request t)
  let (z,t) ← result (← take [.word "outcome",.lb,.word "undefined",.rb] (← same t))
  let (w,t) ← textEnd (← take [.word "outcome",.dot,.word "a"] (← same t))
  whole (.expression a b c d x y z w) t

end Read

end JsProof.Test262.LiteralKeys
