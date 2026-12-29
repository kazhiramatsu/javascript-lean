import Test262EqualityIdentityRun
import Test262StringPairRead

/-!
The reader retains all four equality operators, distinct guard forms, argument types, declaration order and valueOf positions. Symbol and wrapper scripts each require at least one comparison and end in a successful assertion or false error guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityIdentity
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object SymbolId)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := StringPair.lex

namespace Read
open AsyncFromSync (take textToken booleanToken)

def operator : Tokens → Option (Operator × Tokens)
  | ⟨.same,_⟩::t => some (⟨true,false⟩,t)
  | ⟨.word "!==",_⟩::t => some (⟨true,true⟩,t)
  | ⟨.word "==",_⟩::t => some (⟨false,false⟩,t)
  | ⟨.word "!=",_⟩::t => some (⟨false,true⟩,t)
  | _ => none

def diagnostic (t : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.start "throw" t)
  let (_,t) ← textToken t
  take [.rp,.semi,.rc] t

def scalar : Tokens → Option (Scalar × Tokens)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.plus,_⟩::⟨.number 0,_⟩::t => some (.number 0,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.negativeZero,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | t => do
    let (b,t) ← booleanToken t
    pure (.boolean b,t)

def brand : Scalar → String
  | .boolean _ => "Boolean"
  | .number _ | .negativeZero => "Number"
  | .string _ => "String"

def operand : Tokens → Option (Operand × Tokens)
  | ⟨.word "x",_⟩::t => some (.x,t)
  | ⟨.word "y",_⟩::t => some (.y,t)
  | ⟨.word "new",_⟩::⟨.word "Object",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.new .empty,t)
  | ⟨.word "new",_⟩::⟨.word f,_⟩::⟨.lp,_⟩::t => do
    let (p,t) ← scalar t
    let t ← take [.rp] t
    if f = "Object" then pure (.new (.ordinary p),t)
    else
      guard (f = brand p)
      pure (.new (.intrinsic p),t)
  | _ => none

inductive Form where
  | plain
  | inverted
  | expected

def form : Tokens → Form × Tokens
  | ⟨.bang,_⟩::⟨.lp,_⟩::t => (.inverted,t)
  | ⟨.lp,_⟩::t => (.expected,t)
  | t => (.plain,t)

def expected (shape : Form) (t : Tokens) : Option (Bool × Tokens) := do
  match shape with
  | .plain => pure (false,t)
  | .inverted => pure (true,← take [.rp] t)
  | .expected => booleanToken (← take [.rp,.word "!=="] t)

def statement : Tokens → Option (Statement × Tokens)
  | ⟨.word "var",_⟩::t => do
    let t ← take [.word "x",.comma,.word "y",.semi,.word "x",.eq,.lc,.rc,.semi,
      .word "y",.eq,.word "x",.semi] t
    pure (.share,t)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t => do
    let (shape,t) := form t
    let (left,t) ← operand t
    let (op,t) ← operator t
    let (right,t) ← operand t
    let (b,t) ← expected shape t
    pure (.compare left op right b,← diagnostic t)
  | _ => none

def statements : Nat → Tokens → Option (List Statement)
  | 0,_ => none
  | n+1,t => do
    let (head,t) ← statement t
    match t with
    | [] =>
      let .compare .. := head | none
      pure [head]
    | _ => pure (head::(← statements n t))

def declare (name : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "var",.word name,.eq,.word "Symbol",.lp] t)
  pure (s,← take [.rp,.semi] t)

def localId : Tokens → Option (Local × Tokens)
  | ⟨.word "symA",_⟩::t => some (.a,t)
  | ⟨.word "symB",_⟩::t => some (.b,t)
  | _ => none

def reference (t : Tokens) : Option (Reference × Tokens) := do
  let (x,t) ← localId t
  match t with
  | ⟨.dot,_⟩::u => pure (⟨x,true⟩,← take [.word "valueOf",.lp,.rp] u)
  | _ => pure (⟨x,false⟩,t)

def assertion (t : Tokens) : Option (Assertion × Tokens) := do
  let (left,t) ← reference (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (op,t) ← operator t
  let (right,t) ← reference t
  let (b,t) ← booleanToken (← take [.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (⟨left,op,right,b⟩,← take [.rp,.semi] t)

def assertions : Nat → Tokens → Option (List Assertion)
  | 0,_ => none
  | n+1,t => do
    let (head,t) ← assertion t
    match t with
    | [] => pure [head]
    | _ => pure (head::(← assertions n t))

end Read

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "var",_⟩::⟨.word "symA",_⟩::_ =>
    let (a,t) ← Read.declare "symA" ts
    let (b,t) ← Read.declare "symB" t
    pure (.symbols a b (← Read.assertions 32 t))
  | _ => pure (.wrappers (← Read.statements 32 ts))

end JsProof.Test262.EqualityIdentity
