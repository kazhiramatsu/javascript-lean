import Test262DynamicArgumentSetup

/-!
A comma sequence is admitted only within grouping parentheses or an index. The top-level argument reader consumes a single AssignmentExpression. Comments and annotations never substitute for a computed argument or a namespace read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync.Read (take sameLine)

def group : Nat → Reader (List Nat × Text)
  | 0,_ => none
  | n+1,⟨.lp,_⟩ :: ts => do
    let (g,t) ← group n ts
    return (g,← take [.rp] t)
  | n+1,⟨.number v,_⟩ :: ⟨.comma,_⟩ :: ts => do
    let ((ignored,text),t) ← group n ts
    return ((v :: ignored,text),t)
  | _+1,⟨.str text,_⟩ :: rest => some (([],text),rest)
  | _+1,_ => none

def subscript : Nat → Reader Field
  | 0,_ => none
  | _+1,⟨.str key,_⟩ :: ⟨.rb,_⟩ :: ts => do
    let x ← Modules.Parse.ascii key
    guard (field x)
    return (.named x,ts)
  | _+1,⟨.number n,_⟩ :: ⟨.rb,_⟩ :: ts => some (.index [] n,ts)
  | fuel+1,⟨.number n,_⟩ :: ⟨.comma,_⟩ :: ts => do
    let (.index ignored last,t) ← subscript fuel ts | none
    return (.index (n :: ignored) last,t)
  | _+1,_ => none

def path (x : String) (calls : Nat) : Reader Expr
  | ⟨.lb,_⟩ :: ts => do
    let (p,t) ← subscript ts.length ts
    return (.path x calls (some p),t)
  | ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ts => do
    guard (field k)
    return (.path x calls (some (.named k)),ts)
  | ts => some (.path x calls none,ts)

def test (strict : Bool) : Reader Test
  | ⟨.word "true",_⟩ :: ts => some (.bool true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.bool false,ts)
  | ⟨.word "delete",_⟩ :: ts => do
    let t ← take [.word "void",.word "typeof",.plus,.minus,.word "~",.bang,.number 0] ts
    return (.removeValue,t)
  | ts => do let (x,t) ← ident strict ts; return (.name x,t)

def conditional (strict : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let (a,t) ← test strict ts
  match t with
  | ⟨.word "?",_⟩ :: t =>
    let (yes,t) ← ident strict t
    let (no,t) ← ident strict (← take [.colon] t)
    return (.branch a yes no,t)
  | ⟨.both,_⟩ :: t =>
    let (other,t) ← ident strict t
    return (.logical false a other,t)
  | ⟨.word "||",_⟩ :: t =>
    let (other,t) ← ident strict t
    return (.logical true a other,t)
  | _ => none

def store (strict : Bool) (lhs : Place) (concat : Bool) (ts : Tokens) :
    Option (Expr × Tokens) := do
  let (rhs,t) ← ident strict ts
  return (.assign lhs concat rhs,t)

def postfixExpr (strict : Bool) (x : String) : Reader Expr
  | ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ⟨.eq,_⟩ :: t => do
    guard (field k)
    store strict (.property x k) false t
  | ⟨.eq,_⟩ :: t => store strict (.name x) false t
  | ⟨.addEq,_⟩ :: t => store strict (.name x) true t
  | ⟨.plus,_⟩ :: t => do
    let (y,t) ← ident strict t
    return (.append x y,t)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => path x 2 t
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => path x 1 t
  | ⟨.word template,_⟩ :: t => do
    let '`' :: chars := bytes template | none
    return (.tagged x (chars.map Char.toNat),t)
  | t => path x 0 t

def literalExpr (strict : Bool) : Reader Expr
  | ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: t => some (.array none,t)
  | ⟨.lb,_⟩ :: t => do
    let (x,t) ← ident strict t
    return (.array (some x),← take [.rb] t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.object none,t)
  | ⟨.lc,_⟩ :: t => do
    let t ← take [.word "toString",.lp,.rp,.lc,.word "return"] t
    guard (sameLine t)
    let (v,t) ← ref strict t
    return (.object (some v),← take [.semi,.rc,.rc] t)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t =>
    some (.arrow,t)
  | ⟨.lp,_⟩ :: t => do
    let ((ignored,text),t) ← group t.length t
    return (.literal ignored text,← take [.rp] t)
  | ⟨.str x,_⟩ :: t => some (.literal [] x,t)
  | _ => none

def expression (strict : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some result := literalExpr strict ts then return result
  if let some result := conditional strict ts then return result
  let (x,t) ← ident strict ts
  postfixExpr strict x t

end JsProof.Test262.DynamicArgument.Read
