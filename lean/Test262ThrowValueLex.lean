import Test262ThrowValueProgram
import Test262ForInGuardLex

/-!
Read at most one infix operator per unparenthesized operand. Parentheses and conditional arms are recursively parsed at bounded depth. Decimal tokens use ObjectBox.Scanner's coefficient and scale convention. No unparsed chunk of an operand can be spliced into an operator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowValue
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take)
open JsProof.Values (Datum Number)
open JsProof.Objects.Compound (Binary)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '<','<'::'='::_ | '<','<'::'<'::_ | '>','>'::'>'::_ | '>','>'::'='::_ => none
  | '<','<'::cs => some (.symbol (.word "<<"),cs)
  | '>','>'::cs => some (.symbol (.word ">>"),cs)
  | '?','?'::_ | '?','.'::_ | '%','='::_ | '/','='::_ => none
  | '?',cs => some (.symbol (.word "?"),cs)
  | '%',cs => some (.symbol (.word "%"),cs)
  | '/','/'::cs => ForInGuard.piece line '/' ('/'::cs)
  | '/','*'::cs => ForInGuard.piece line '/' ('*'::cs)
  | '/',cs => some (.symbol (.word "/"),cs)
  | c,cs => ForInGuard.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if digit c then
      let (xs,tail) ← ObjectBox.Scanner.numeric c cs
      pure (ObjectBox.Scanner.emit line xs (← scan n false tail))
    else
      let (p,tail) ← piece line c cs
      pure (p.emit line (← scan n p.after tail))

def lex (src : String) : JsProof.Result Tokens :=
  let cs := bytes src
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "throwValue" "unsupported numeric or throw expression token"

def signed (neg : Bool) (v : Number) : Datum := .number (if neg then v.negate else v)

def numeric (neg : Bool) : Tokens → Option (Datum × Tokens)
  | ⟨.word "Infinity",_⟩::ts => some (signed neg Number.posInfinity,ts)
  | ⟨.number n,_⟩::ts => some (signed neg (.ofNat n),ts)
  | ⟨.tenths n digits,_⟩::ts => do
    guard (0 < digits && digits < 20)
    let x ← Decimal.ofRatio neg n (10^digits)
    pure (.number x,ts)
  | _ => none

theorem fraction {neg n digits x line ts rest}
    (h : numeric neg (⟨.tenths n digits,line⟩::ts) = some (.number x,rest)) :
    Decimal.Rounded neg n (10^digits) x ∧ rest = ts := by
  rw [numeric] at h
  obtain ⟨_,_,h⟩ := GeneratorMeta.unpack h
  obtain ⟨_,ratio,h⟩ := GeneratorMeta.unpack h
  cases h
  exact ⟨(Decimal.ofRatio_iff ..).mp ratio,rfl⟩

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.str x,_⟩::ts => some (.text x,ts)
  | ⟨.plus,_⟩::ts => numeric false ts
  | ⟨.minus,_⟩::ts => numeric true ts
  | ts => numeric false ts

def binding : Tokens → Option (Name × Tokens)
  | ⟨.word "a",_⟩::ts => some (.a,ts)
  | ⟨.word "b",_⟩::ts => some (.b,ts)
  | ⟨.word "ex",_⟩::ts => some (.ex,ts)
  | _ => none

abbrev Reader := Tokens → Option (Expr × Tokens)

def atom (recurse : Reader) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some rest := take [.lp] ts then
    let (x,tail) ← recurse rest
    pure (x,← take [.rp] tail)
  else if let some (name,rest) := binding ts then pure (.read name,rest)
  else
    let (v,tail) ← literal ts
    pure (.value v,tail)

def term (recurse : Reader) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some rest := take [.bang] ts then
    let (x,tail) ← atom recurse rest
    pure (.negate x,tail)
  else atom recurse ts

def combine : Lexeme → Option (Expr → Expr → Expr)
  | .both => some (Expr.logical false)
  | .word "||" => some (Expr.logical true)
  | .plus => some (Expr.binary .add)
  | .minus => some (Expr.binary .sub)
  | .star => some (Expr.binary .mul)
  | .word "/" => some (Expr.binary .div)
  | .word "%" => some (Expr.binary .mod)
  | .word "<<" => some (Expr.binary .shl)
  | .word ">>" => some (Expr.binary .shr)
  | _ => none

def simple (recurse : Reader) (ts : Tokens) : Option (Expr × Tokens) := do
  let (a,ts) ← term recurse ts
  if let op::rest := ts then
    if let some join := combine op.lexeme then
      let (b,tail) ← term recurse rest
      pure (join a b,tail)
    else pure (a,ts)
  else pure (a,ts)

def expression : Nat → Reader
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← simple (expression n) ts
    if let some rest := take [.word "?"] ts then
      let (x,tail) ← expression n rest
      let (y,tail) ← expression n (← take [.colon] tail)
      pure (.choose a x y,tail)
    else pure (a,ts)

end JsProof.Test262.ThrowValue
