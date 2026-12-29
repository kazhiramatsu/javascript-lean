import Test262CallActivationRun

/-!
One to three distinct top-level function declarations. Every observation names its corresponding declaration. The optional else-if continues only after a successful negative test. All declaration text after return and all failure branches are consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

open AsyncFromSync (take start textToken)

abbrev lex := StringPair.lex

def name : Reader String
  | ⟨.word s,_⟩::t => do
    guard (["x","a","b","c"].contains s)
    pure (s,t)
  | _ => none

def number : Reader Nat
  | ⟨.number n,_⟩::t => do guard (n ≤ 9007199254740991); pure (n,t)
  | _ => none

def separated (item : Reader A) : Nat → Reader (List A)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← item ts
    match t with
    | ⟨.rp,_⟩::rest => pure ([v],rest)
    | ⟨.comma,_⟩::rest => do
      let (more,t) ← separated item n rest
      pure (v::more,t)
    | _ => none

def arguments (item : Reader A) : Reader (List A)
  | ⟨.rp,_⟩::t => some ([],t)
  | ts => separated item 32 ts

def shadow : Reader String
  | ⟨.word "x",_⟩::t => some ("x",t)
  | ⟨.word "arguments",_⟩::t => some ("arguments",t)
  | _ => none

def inner : Reader (Option String)
  | ⟨.word "function",_⟩::ts => do
    let (x,t) ← shadow ts
    let t ← start "return" (← take [.lp,.rp,.lc] t)
    pure (some x,← take [.number 7,.semi,.rc] t)
  | ts => some (none,ts)

def expression : Reader Expr
  | ⟨.word "x",_⟩::⟨.star,_⟩::t => do
    pure (.cube,← take [.word "x",.star,.word "x"] t)
  | ⟨.word "x",_⟩::t => some (.direct,t)
  | ⟨.str s,_⟩::t => do pure (.concat s,← take [.plus,.word "x"] t)
  | ⟨.word "typeof",_⟩::t => do
    let (name,t) ← shadow t
    pure (.tag name,t)
  | ⟨.lp,_⟩::t => do
    let t ← take [.word "b",.same,.word "undefined",.rp] t
    match t with
    | ⟨.both,_⟩::t => do pure (.missing true,← take [.lp,.word "c",.same,.word "undefined",.rp] t)
    | _ => pure (.missing false,t)
  | _ => none

def statements : Reader Expr
  | ⟨.word "delete",_⟩::t => do
    let t ← start "return" (← take [.word "a",.semi] t)
    pure (.removeFirst,← take [.word "a"] t)
  | t => do expression (← start "return" t)

def code (id : String) : Reader Code := fun ts => do
  let (names,t) ← arguments name (← take [.word "function",.word id,.lp] ts)
  let t ← take [.lc] t
  let (hasVar,t) := if let some more := take [.word "var",.word "x",.semi] t then (true,more)
    else (false,t)
  let (expr,t) ← statements t
  let (nested,t) ← inner (← take [.semi] t)
  pure (⟨names,hasVar,expr,nested⟩,← take [.rc] t)

def expected : Reader Expected
  | ⟨.word "true",_⟩::t => some (.boolean true,t)
  | ⟨.word "false",_⟩::t => some (.boolean false,t)
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.word "Function",_⟩::t => do pure (.prototype,← take [.dot,.word "prototype"] t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ts => do
    let (n,t) ← number ts
    pure (.number n,t)

def throwing (ts : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Test262Error",.lp] (← start "throw" ts)
  let (_,t) ← textToken t
  take [.rp,.semi] t

inductive Shape where
  | assertion | negative | guarded

def begin : Reader Shape
  | ⟨.word "assert",_⟩::t => do
    pure (.assertion,← take [.dot,.word "sameValue",.lp] t)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::⟨.bang,_⟩::t => do pure (.guarded,← take [.lp] t)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t => some (.negative,t)
  | _ => none

def Shape.token : Shape → Lexeme
  | .assertion => .comma
  | .guarded => .same
  | .negative => .word "!=="

def Shape.close : Shape → Tokens → Option Tokens
  | .assertion => take [.rp,.semi]
  | .guarded => fun ts => do take [.rc] (← throwing (← take [.rp,.rp,.lc] ts))
  | .negative => fun ts => do throwing (← take [.rp] ts)

def clause (id : String) (c : Code) : Reader Check := fun ts => do
  let (kind,t) ← begin ts
  let (args,t) ← arguments number (← take [.word id,.lp] t)
  let (project,t) := if let some u := take [.dot,.word "constructor",.dot,.word "prototype"] t
    then (true,u) else (false,t)
  let (wanted,t) ← expected (← take [kind.token] t)
  let harness := match kind with | .assertion => true | _ => false
  pure (⟨c,args,project,harness,wanted⟩,← kind.close t)

def group (id : String) : Reader (List Check) := fun ts => do
  let (c,t) ← code id ts
  let (first,t) ← clause id c t
  match t with
  | ⟨.word "else",_⟩::more => do
    guard (!first.harness)
    let (second,t) ← clause id c more
    guard (!second.harness)
    pure ([first,second],t)
  | _ => pure ([first],t)

def declarations : Reader Program := fun ts => do
  let (xs,t) ← group "f1" ts
  if t.isEmpty then return (.ordinary xs,t)
  let (ys,t) ← group "f2" t
  if t.isEmpty then return (.ordinary (xs ++ ys),t)
  let (zs,t) ← group "f3" t
  pure (.ordinary (xs ++ ys ++ zs),t)

end JsProof.Test262.CallActivation
