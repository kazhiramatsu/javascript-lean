import Test262ComputedOrderSyntax
import Test262RuntimeLex
import Test262Source
import ObjectDefineOwn
import ObjectRules

/-!
The grammar preserves source operation order. A getter can return a primitive, a setter can increment the cell, and either may throw a Test262Error. Each fresh object or class has a distinct binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

def lex (s : String) : Result Tokens :=
  match Runtime.Lex.scan false (s.utf8ByteSize+1) true (bytes s) with
  | none => reject "unsupported-token" "computed accessor"
  | some ts => .ok ts

def value : Atom → Objects.Value
  | .number n => .primitive (.number (.ofNat n))
  | .text s => .primitive (.text s)
  | .symbol second => .symbol (if second then 1 else 0)

def key (x : Atom) : Option Key := x.convert ⟨false,true⟩

inductive Code where
  | read (v : Atom)
  | touch
  | unreachable (message : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  name : Atom
  code : Code
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operation where
  | get (name expected : Atom)
  | set (name rhs : Atom)
  | count (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Group where
  isClass : Bool
  binding : String
  entries : List Entry
  operations : List Operation
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  setter : Bool
  symbol : Bool
  groups : List Group
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none
  | _,_ => none

def number : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def text : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def word : Tokens → Option (String × Tokens)
  | ⟨.word s,_⟩::t => some (s,t)
  | _ => none

def atom (sym : Bool) : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "s",_⟩::t => if sym then some (.symbol false,t) else none
  | _ => none

def plain (ts : Tokens) : Option (Atom × Tokens) := do
  let (w,t) ← word ts
  pure (.text ((bytes w).map Char.toNat),t)

def bracket (sym : Bool) (ts : Tokens) : Option (Atom × Tokens) := do
  let (a,t) ← atom sym (← take [.lb] ts)
  pure (a,← take [.rb] t)

def property (sym : Bool) (ts : Tokens) : Option (Atom × Tokens) :=
  bracket sym ts <|> plain ts

def access (sym : Bool) : Tokens → Option (Atom × Tokens)
  | ⟨.dot,_⟩::t => plain t
  | ts => bracket sym ts

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def finish (ts : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] ts)
  take [.rp,.semi] t

def noLine : Tokens → Bool
  | t::_ => !t.line
  | [] => false

end Read

end JsProof.Test262.ComputedAccess
