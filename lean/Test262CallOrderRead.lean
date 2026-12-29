import Test262CallInvalid
import Test262CompoundNumbers
import ObjectArrayIteratorBody

/-!
The outer argument list and the diagnostic's expression are both parsed. The reader accepts a small sequence of assignments, throwing argument calls and an empty dense spread with a trailing comma. It does not generalize the comma to an omitted expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallOrder
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect Collected)
open RelationOrder (Store State bind num)
open GeneratorMeta (unpack repack ascii)

abbrev V := Objects.Value
abbrev Tokens := RelationOrder.Tokens

inductive Program where
  | assign (n : Nat)
  | unbound (n : Nat)
  | sum (n expected : Nat)
  | throws (x y other expected : Text)
  | spread
  deriving Repr, DecidableEq, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,_,'!'::'='::'='::cs => do pure (.notEqual::(← scan n false cs))
  | n+1,ln,'.'::'.'::'.'::cs => do pure (.standard ⟨.word "...",ln⟩::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,t) ← Runtime.Lex.read false line c cs
    let rest ← scan n part.after t
    match part with
    | .space _ => pure rest
    | .symbol k => pure (.standard ⟨k,line⟩::rest)

def lex (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) true (bytes s) with
  | none => reject "unsupported-token" "call arguments"
  | some ts => .ok ts

namespace Read
open ComputedReserved.Read (take)
open RelationOrder.Read (noLine notEqual string)

def number : Tokens → Option (Nat × Tokens)
  | .standard ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def done (p : Program) : Tokens → Option Program
  | [] => some p
  | _ => none

def decl := take [.word "function",.word "f_arg",.lp,.rp,.lc,.rc]
def call := take [.word "f_arg",.lp]
def tail := take [.rp,.semi]
def fail (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  noLine t
  pure (← string (← take [.word "new",.word "Test262Error",.lp] t)).2

def diagnostic (expr : Tokens → Option Tokens) (t : Tokens) : Option Tokens := do
  let t ← expr (← take [.plus,.lp] (← fail t))
  take [.rp,.rp,.semi,.rc] t

def assign (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "x",.eq] (← call (← decl t)))
  done (.assign n) (← take [.comma,.word "x",.rp,.semi] t)

def unboundArgs (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "x",.comma,.word "x",.eq] (← call t))
  pure (n,← take [.rp] t)

def catcher := take [.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp]

def unbound (t : Tokens) : Option Program := do
  let (n,t) ← unboundArgs (← take [.word "try",.lc] (← decl t))
  let t ← diagnostic (fun xs => do pure (← unboundArgs xs).2) (← take [.semi] t)
  let t ← take [.lp,.word "e",.word "instanceof",.word "ReferenceError",.rp] (← catcher t)
  let t ← take [.word "true",.rp,.lc] (← notEqual t)
  done (.unbound n) (← take [.rc] (← diagnostic (take [.word "e"]) t))

def sumArgs (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "x",.eq] (← call t))
  let t ← take [.comma,.word "y",.eq,.word "x",.comma,.word "x",.plus,.word "y",.rp] t
  pure (n,t)

def sum (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "f_arg",.lp,.word "x",.comma,.word "y",.comma,.word "z",
    .rp,.lc,.word "return"] t
  noLine t
  let (n,t) ← sumArgs (← take [.word "z",.semi,.rc,.word "if",.lp] t)
  let (expected,t) ← number (← notEqual t)
  done (.sum n expected) (← diagnostic (fun xs => do pure (← sumArgs xs).2) (← take [.rp,.lc] t))

def closure (name : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.word "function",.lp,.rp,.lc,.word "throw"] t
  noLine t
  let (s,t) ← string t
  pure (s,← take [.semi,.rc,.semi] t)

def calls (t : Tokens) : Option Tokens := do
  take [.word "x",.lp,.rp,.comma,.word "y",.lp,.rp,.rp] (← call t)

def throws (t : Tokens) : Option Program := do
  let (x,t) ← closure "x" t
  let (y,t) ← closure "y" t
  let t ← calls (← take [.word "try",.lc] (← decl t))
  let t ← diagnostic calls (← take [.semi] t)
  let (other,t) ← string (← take [.word "e",.same] (← catcher t))
  let t ← fail (← take [.rp,.lc] t)
  let t ← take [.rp,.semi,.rc,.word "else",.lc,.word "if",.lp,.word "e"] t
  let (expected,t) ← string (← notEqual t)
  let t ← diagnostic (take [.word "e"]) (← take [.rp,.lc] t)
  done (.throws x y other expected) (← take [.rc,.rc] t)

def spread (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "foo",.lp,.rp,.lc,.rc] t
  done .spread (← take [.word "foo",.lp,.word "...",.lb,.rb,.comma,.rp,.semi] t)
end Read

def parse (t : Tokens) : Option Program :=
  match t with
  | .standard ⟨.word "var",_⟩::_ => Read.throws t
  | .standard ⟨.word "function",_⟩::.standard ⟨.word "foo",_⟩::_ => Read.spread t
  | _ => Read.assign t <|> Read.unbound t <|> Read.sum t

end JsProof.Test262.CallOrder
