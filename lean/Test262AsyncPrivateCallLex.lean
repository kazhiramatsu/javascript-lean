import Test262ComputedDecimalLex
import Test262ClassElementsLex
import Test262AsyncPromise

/-!
Admit the exact subset of class declarations, private names and async return literals used by these two clients. Preserve line terminators through comments, especially at ASI and async/return/arrow boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)

abbrev Tokens := Classes.WithComputed.Tokens
abbrev Tag := Classes.WithComputed.Kind
abbrev Input := List Char

def lineRest : Input → Option Input
  | [] => some []
  | c::cs => if lineEnd c then some (c::cs)
    else if c.toNat < 128 then lineRest cs else none

/-- Only an immediately adjacent #m is a private name. A plain word
cannot contain '#', so this token is distinct from every public name.
Ordinary quoted text is represented by the separate text token. -/
def unit (line : Bool) (c : Char) (cs : Input) :
    Option (Classes.WithComputed.Token × Input) := do
  if c = '#' then
    let 'm'::rest := cs | none
    guard (Classes.DecimalKeys.Lex.boundary rest || rest.head? == some '.')
    pure (⟨.word "#m",line⟩,rest)
  else
    let (.plain t,rest) ← Classes.DecimalKeys.Lex.next line c cs | none
    guard (t.kind ≠ .word "#m")
    pure (t,rest)

def scan : Nat → Bool → Input → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,'/'::'*'::cs => do
    let (changed,t) ← block cs
    scan n (line || changed) t
  | n+1,line,'/'::'/'::cs => do
    let t ← lineRest cs
    scan n line t
  | n+1,line,c::cs =>
    if whitespace c then scan n (line || lineEnd c) cs
    else do
      let (t,rest) ← unit line c cs
      pure (t :: (← scan n false rest))

def lex (body : String) : JsProof.Result Tokens :=
  match scan body.utf8ByteSize false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported private async class token"

inductive Form where
  | arrow | field | method | generator
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.methodBody : Form → Bool
  | .method | .generator => true
  | _ => false

def Form.generatorBody (f : Form) := decide (f = .generator)

structure Program where
  form : Form
  expression : Bool
  result : Datum
  expected : Datum
  returned : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,t::ts => if k = t.kind then take ks ts else none
  | _,_ => none

def sameLine : Tokens → Option Tokens
  | t::ts => if t.line then none else some (t::ts)
  | [] => none

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.text s,_⟩::t => some (.text s,t)
  | ⟨.natural n,_⟩::t => some (.number (.ofNat n),t)
  | _ => none

def classHead : Tokens → Option (Bool × Tokens)
  | ⟨.word "class",_⟩::t => do pure (false,← take [.word "C",.lc] t)
  | t => do pure (true,← take [.word "var",.word "C",.assign,.word "class",.lc] t)

def boundary (expr : Bool) : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | t::ts => if expr && !t.line then none else some (t::ts)
  | [] => none

def endClass (expr : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.rc] ts
  boundary expr t

def endChain (ts : Tokens) : Option Tokens :=
  take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

end Read

end JsProof.Test262.AsyncPrivateCall
