import FlowExpr
import FlowScope
import FlowLexical

/-! A closed strict module of named function declarations. Parse a single
statement or block for each control-flow body. Check the entire program
before exposing its source tree to the evaluator. -/
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Reader

private def endHere : Tokens → Bool
  | [] | ⟨.semi,_,_⟩ :: _ | ⟨.rc,_,_⟩ :: _ => true
  | t :: _ => t.line

private def terminate : Tokens → Result Tokens
  | ⟨.semi,_,_⟩ :: rest => .ok rest
  | ts => if endHere ts then .ok ts else failAt ts "expected a statement terminator"

private def localDecl (expr : Read Expr) (writable : Bool) (ts : Tokens) :
    Result (Stmt × Tokens) := do
  let (x, rest) ← bindingName ts
  match rest with
  | ⟨.eq,_,_⟩ :: tail =>
    let (value, more) ← expr tail
    return (.declare writable x (value.namedLocal x), more)
  | _ =>
    if !writable then failAt rest "const needs an initializer"
    return (.declare true x (.lit .undef), rest)

private def simple (expr : Read Expr) : Read Stmt
  | ⟨.word "let",_,_⟩ :: ts => localDecl expr true ts
  | ⟨.word "const",_,_⟩ :: ts => localDecl expr false ts
  | ts => do
    let (value, rest) ← fullExpression expr ts
    return (.expr value, rest)

private def condition (expr : Read Expr) (ts : Tokens) : Result (Expr × Tokens) := do
  let (test, rest) ← fullExpression expr (← expect .lp "expected '(' before condition" ts)
  return (test, ← expect .rp "expected ')' after condition" rest)

private def branch (expr : Read Expr) (block : Read Stmt) (ts : Tokens) :
    Result (Stmt × Tokens) := do
  let (test, ts) ← condition expr ts
  let (yes, rest) ← block ts
  match rest with
  | ⟨.word "else",_,_⟩ :: tail =>
    let (no, more) ← block tail
    return (.branch test yes no, more)
  | _ => return (.branch test yes .skip, rest)

/-- A three-clause for initializer uses the grammar with [In] disabled.
Grouping and a conditional consequent restore [In]. A property named
"in" after a dot is an IdentifierName, even at the outermost level. -/
private def exposedIn : Tokens → Nat → Nat → Bool → Bool
  | [],_,_,_ => false
  | t::ts,depth,questions,property => match t.kind with
    | .semi => if depth = 0 then false else exposedIn ts depth questions false
    | .lp | .lb | .lc => exposedIn ts (depth+1) questions false
    | .rp | .rb | .rc => exposedIn ts (depth-1) questions false
    | .dot => exposedIn ts depth questions true
    | .question => exposedIn ts depth (if depth = 0 then questions+1 else questions) false
    | .colon => exposedIn ts depth (if depth = 0 then questions-1 else questions) false
    | .word "in" =>
      if depth = 0 && questions = 0 && !property then true else exposedIn ts depth questions false
    | _ => exposedIn ts depth questions false

private def forHeader (expr : Read Expr) (ts : Tokens) :
    Result (Option Stmt × Expr × Expr × Tokens) := do
  let ts ← expect .lp "expected '(' after for" ts
  if exposedIn ts 0 0 false then failAt ts "invalid in operator in for initializer"
  let (init, rest) ← match ts with
    | ⟨.semi,_,_⟩ :: tail => pure (none, tail)
    | _ => do
      let (stmt, tail) ← simple expr ts
      pure (some stmt, ← expect .semi "expected ';' after initializer" tail)
  let (test, rest) ← match rest with
    | ⟨.semi,_,_⟩ :: tail => pure (Expr.lit (flag true), tail)
    | _ => do
      let (test, tail) ← fullExpression expr rest
      pure (test, ← expect .semi "expected ';' after loop test" tail)
  match rest with
  | ⟨.rp,_,_⟩ :: more => return (init, test, .lit .undef, more)
  | _ =>
    let (update, more) ← fullExpression expr rest
    return (init, test, update, ← expect .rp "expected ')' after loop update" more)

private def forStmt (expr : Read Expr) (block : Read Stmt) (ts : Tokens) :
    Result (Stmt × Tokens) := do
  let (init, test, update, rest) ← forHeader expr ts
  let (body, more) ← block rest
  -- Keep update separate so continue executes it, and break skips it.
  let step := match init with
    | some (.declare true name _) => Expr.nextBinding name update
    | _ => update
  let loop := Stmt.forLoop test step body
  match init with
  | some stmt => return (.block (Lexical.header stmt loop), more)
  | none => return (loop, more)

private def catchName : Read (Option String)
  | ⟨.lp,_,_⟩ :: tail => do
    let (param, rest) ← bindingName tail
    return (some param, ← expect .rp "expected ')' after catch binding" rest)
  | ts => .ok (none, ts)

private def tryStmt (block : Read Stmt) (ts : Tokens) : Result (Stmt × Tokens) := do
  let (body, rest) ← block ts
  let (inner, tail) ← match rest with
    | ⟨.word "catch",_,_⟩ :: ts => do
      let (param, ts) ← catchName ts
      let (handler, more) ← block ts
      pure (Stmt.handle body param handler, more)
    | ⟨.word "finally",_,_⟩ :: _ => pure (body, rest)
    | _ => failAt rest "expected catch or finally"
  match tail with
  | ⟨.word "finally",_,_⟩ :: ts =>
    let (after, more) ← block ts
    return (.cleanup inner after, more)
  | _ => return (inner, tail)

private def statement (expr : Read Expr) (block sub : Read Stmt) : Read Stmt
  | ⟨.word "function",_,_⟩ :: ts => failAt ts "nested function declaration"
  | ⟨.semi,_,_⟩ :: rest => .ok (.skip, rest)
  | ⟨.word "if",_,_⟩ :: ts => branch expr sub ts
  | ⟨.word "while",_,_⟩ :: ts => do
    let (test, rest) ← condition expr ts
    let (body, more) ← sub rest
    return (.loop test body, more)
  | ⟨.word "for",_,_⟩ :: ts => forStmt expr sub ts
  | ⟨.word "try",_,_⟩ :: ts => tryStmt block ts
  | ⟨.word "break",_,_⟩ :: ts => do return (.breakLoop, ← terminate ts)
  | ⟨.word "continue",_,_⟩ :: ts => do return (.nextLoop, ← terminate ts)
  | ⟨.word "return",_,_⟩ :: ts => do
    if endHere ts then return (.ret (.lit .undef), ← terminate ts)
    let (x, rest) ← fullExpression expr ts
    return (.ret x, ← terminate rest)
  | ⟨.word "throw",_,_⟩ :: ts => do
    if endHere ts then failAt ts "throw needs an expression on the same line"
    let (x, rest) ← fullExpression expr ts
    return (.raise x, ← terminate rest)
  | ts => do
    if let ⟨.lc,_,_⟩ :: _ := ts then return ← block ts
    let (stmt, rest) ← simple expr ts
    return (stmt, ← terminate rest)

/-- Single-statement bodies exclude lexical declarations. Consuming
a nested statement in full binds an else to the nearest unmatched if.
A try, catch or finally clause always uses the braced reader. -/
private def nested (expr : Read Expr) (block : Read Stmt) : Nat → Read Stmt
  | 0, ts => failAt ts "statement nesting limit"
  | n+1, ts =>
    match ts with
    | ⟨.word "let",_,_⟩ :: _ | ⟨.word "const",_,_⟩ :: _ | ⟨.word "class",_,_⟩ :: _ =>
      failAt ts "lexical declaration requires a block"
    | _ => statement expr block (nested expr block n) ts

private def statements : Nat → Read (List Stmt)
  | 0, ts => failAt ts "block limit"
  | _+1, [] => failAt [] "unterminated block"
  | _+1, ⟨.rc,_,_⟩ :: rest => .ok ([], rest)
  | n+1, ts => do
    let block : Read Stmt := fun more => do
      let (body, rest) ← statements n (← expect .lc "expected a braced block" more)
      return (.block (Lexical.prepare body), rest)
    let functionBlock : Read (List Stmt) := fun more => do
      let (body, rest) ← statements n more
      return (Lexical.prepare body,rest)
    let expr := expression functionBlock (n+1)
    let (head, rest) ← match ts with
      | ⟨.word "class",_,_⟩ :: rest => classDeclaration functionBlock (n+1) rest
      | _ => statement expr block (nested expr block n) ts
    let (tail, rest) ← statements n rest
    return (head :: tail, rest)

private def declaration (budget : Nat) (ts : Tokens) : Result (Decl × Tokens) := do
  let (exported, ts) := match ts with
    | ⟨.word "export",_,_⟩ :: more => (true, more)
    | _ => (false, ts)
  let (fn, ts) ← bindingName (← expect (.word "function") "expected a function declaration" ts)
  let (params, ts) ← parameters budget (← expect .lp "expected '(' after function name" ts)
  let (body, ts) ← statements budget (← expect .lc "expected a function body" ts)
  return (⟨fn, params, exported, Lexical.prepare body⟩, ts)

private def declarations : Nat → Tokens → Result Module
  | _, [] => .ok []
  | 0, ts => failAt ts "module limit"
  | n+1, ts => do
    let (fn, rest) ← declaration (n+1) ts
    return fn :: (← declarations n rest)

def readModule (ts : Tokens) : Result Module :=
  if ts.isEmpty then failAt ts "expected at least one function"
  else declarations (ts.length + 1) ts

end Reader

def parse (source : String) : Result Module := do
  let tokens ← Reader.lex source
  let m ← Reader.readModule tokens
  Scope.check (tokens.length + 1) m
  return m

end JsProof.Flow
