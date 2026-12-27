import Test262RuntimeLex

/-! A closed Script fragment for runtime-negative tests. No syntax or
unsupported evaluation can itself witness an exception. Global Declaration
Instantiation and the lexical environments of blocks are separate from
recognizing a complete Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Runtime

inductive Error where
  | test | eval | syntaxError | reference | typeError | range | uri
  | user (constructorName : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def errorName : String → Option Error
  | "Test262Error" => some .test
  | "EvalError" => some .eval
  | "SyntaxError" => some .syntaxError
  | "ReferenceError" => some .reference
  | "TypeError" => some .typeError
  | "RangeError" => some .range
  | "URIError" => some .uri
  | _ => none

inductive Datum where
  | integer (v : Int)
  | singleton (v : Int)
  | undef | null | opaqueObject
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | literal (v : Datum)
  | ref (x : String)
  | first (x : String)
  | plus (x : String) (value : Int)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Condition where
  lhs : Expr
  rhs : Int
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Kind where
  | variable | lexical | constant | resource | classDecl | functionDecl
  deriving Repr, DecidableEq, Lean.ToExpr

structure Binding where
  kind : Kind
  name : String
  deriving Repr, DecidableEq, Lean.ToExpr

def hasBinding (p : Binding → Bool) : List Binding → Bool
  | [] => false
  | b :: bs => p b || hasBinding p bs

theorem hasBinding_of_mem {p : Binding → Bool} {b : Binding} {bs : List Binding}
    (h : b ∈ bs) (hit : p b = true) : hasBinding p bs = true := by
  induction bs with
  | nil => cases h
  | cons a bs ih =>
    cases h with
    | head => simp [hasBinding, hit]
    | tail _ h => simp [hasBinding, ih h]

inductive Op where
  | declare (b : Binding) (value : Option Expr)
  | set (x : String) (e : Expr)
  | global (destination property : String) (value : Int)
  | observe (e : Expr)
  | raise (when : List Condition) (error : Error)
  | dynamic (direct : Bool) (text : Values.Text)
  | enter (locals : List Binding)
  | leave
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  globals : List Binding
  body : List Op
  deriving Repr, DecidableEq, Lean.ToExpr

-- The profiled realm has ordinary global data properties, standard
-- intrinsics and optional Test262 bindings. Only plain lower-case names
-- fresh in that realm can be used for program variables.
def fresh (x : String) : Bool :=
  identifier x && (bytes x).all (fun c => 'a' ≤ c && c ≤ 'z') &&
    !["undefined", "escape", "unescape", "constructor", "assert", "console", "print",
      "arguments", "eval", "using"].contains x

def restricted (x : String) : Bool := x == "undefined" || x == "Infinity" || x == "NaN"

namespace Parse

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def integer : Reader Int
  | ⟨.number n, _⟩ :: ts => some (Int.ofNat n, ts)
  | ⟨.minus, _⟩ :: ⟨.number n, _⟩ :: ts =>
    if n == 0 then none else some (-Int.ofNat n, ts)
  | _ => none

def expr : Reader Expr
  | ⟨.word "null", _⟩ :: ts => some (.literal .null, ts)
  | ⟨.lb, _⟩ :: ts => do
    let (n, ⟨.rb, _⟩ :: rest) ← integer ts | none
    return (.literal (.singleton n), rest)
  | ⟨.word x, _⟩ :: ts => do
    guard (fresh x)
    match ts with
    | ⟨.lb, _⟩ :: ⟨.number 0, _⟩ :: ⟨.rb, _⟩ :: rest => return (.first x, rest)
    | ⟨.plus, _⟩ :: rest =>
      let (n, more) ← integer rest
      return (.plus x n, more)
    | _ => return (.ref x, ts)
  | ts => do
    let (n, rest) ← integer ts
    return (.literal (.integer n), rest)

-- Insert only at an unambiguous boundary. No continuation such as a
-- binary operator, call, or computed property access can begin here.
def endStmt : Tokens → Option Tokens
  | ⟨.semi, _⟩ :: ts => some ts
  | [] => some []
  | ⟨.rc, b⟩ :: ts => some (⟨.rc, b⟩ :: ts)
  | ⟨.word x, true⟩ :: ts =>
    if x == "in" || x == "instanceof" then none else some (⟨.word x, true⟩ :: ts)
  | _ => none

private def condition : Reader Condition := fun ts => do
  let (lhs, ⟨.same, _⟩ :: more) ← expr ts | none
  let (rhs, rest) ← integer more
  return (⟨lhs, rhs⟩, rest)

private def conditions : Reader (List Condition) := fun ts => do
  let (a, more) ← condition ts
  match more with
  | ⟨.both, _⟩ :: next =>
    let (b, rest) ← condition next
    return ([a, b], rest)
  | _ => return ([a], more)

def exception (raw : Bool) : Reader Error
  | ⟨.word "throw", _⟩ :: ⟨.word "new", false⟩ :: ⟨.word name, _⟩ :: ⟨.lp, _⟩ :: ts => do
    let e ← errorName name
    guard (!raw || e != .test)
    let ⟨.rp, _⟩ :: rest := (match ts with | ⟨.str _, _⟩ :: rest => rest | _ => ts) | none
    return (e, ← endStmt rest)
  | _ => none

private def declaration (inside : Bool) (keyword x : String) (line : Bool) (ts : Tokens) :
    Option (Op × Tokens) := do
  let k ← match keyword with
    | "var" => if inside then none else some Kind.variable
    | "let" => some .lexical
    | "const" => some .constant
    | "using" => if inside && !line then some .resource else none
    | _ => none
  guard (fresh x || (!inside && k != .variable && restricted x))
  match ts with
  | ⟨.eq, _⟩ :: more =>
    let (e, rest) ← expr more
    return (.declare ⟨k,x⟩ (some e), ← endStmt rest)
  | _ =>
    guard (k == .variable || k == .lexical)
    return (.declare ⟨k,x⟩ none, ← endStmt ts)

-- Only lexical function forms are admitted in the switch body. This
-- avoids the Annex B outer var binding of a plain function declaration.
private def hoist (inside : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  guard inside
  let ⟨.word x, _⟩ :: ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.lc, _⟩ :: ⟨.rc, _⟩ :: rest := ts | none
  guard (fresh x)
  return (.declare ⟨.functionDecl, x⟩ none, rest)

def statement (inside raw : Bool) : Reader Op
  | ⟨.word "eval", _⟩ :: ⟨.lp, _⟩ :: ⟨.str arg, _⟩ :: ⟨.rp, _⟩ :: ts => do
    guard (!inside)
    return (.dynamic true arg, ← endStmt ts)
  | ⟨.lp, _⟩ :: ⟨.number 0, _⟩ :: ⟨.comma, _⟩ :: ⟨.word "eval", _⟩ :: ⟨.rp, _⟩ ::
      ⟨.lp, _⟩ :: ⟨.str arg, _⟩ :: ⟨.rp, _⟩ :: ts => do
    guard (!inside)
    return (.dynamic false arg, ← endStmt ts)
  | ⟨.word "if", _⟩ :: ⟨.lp, _⟩ :: ts => do
    let (when, ⟨.rp, _⟩ :: ⟨.lc, _⟩ :: more) ← conditions ts | none
    let (e, ⟨.rc, _⟩ :: rest) ← exception raw more | none
    return (.raise when e, rest)
  | t@⟨.word "throw", _⟩ :: ts => do
    let (e, rest) ← exception raw (t :: ts)
    return (.raise [] e, rest)
  | ⟨.word "class", _⟩ :: ⟨.word x, _⟩ :: ⟨.lc, _⟩ :: ⟨.rc, _⟩ :: rest => do
    guard (inside && fresh x)
    return (.declare ⟨.classDecl, x⟩ (some (.literal .opaqueObject)), rest)
  | ⟨.word "async", _⟩ :: ⟨.word "function", false⟩ :: ts =>
    hoist inside (match ts with | ⟨.star, _⟩ :: rest => rest | _ => ts)
  | ⟨.word "function", _⟩ :: ⟨.star, _⟩ :: ts => hoist inside ts
  | ⟨.word word, _⟩ :: ⟨.word x, b⟩ :: ts =>
    if word == "var" || word == "let" || word == "const" || word == "using" then
      declaration inside word x b ts
    else if fresh word && b then some (.observe (.ref word), ⟨.word x, b⟩ :: ts)
    else none
  | ⟨.word x, _⟩ :: ⟨.addEq, _⟩ :: ts => do
    guard (fresh x)
    let (n, rest) ← integer ts
    return (.set x (.plus x n), ← endStmt rest)
  | ⟨.word x, _⟩ :: ⟨.eq, _⟩ :: ⟨.lp, _⟩ :: ⟨.word "this", _⟩ :: ⟨.dot, _⟩ ::
    ⟨.word y, _⟩ :: ⟨.eq, _⟩ :: ts => do
    guard (fresh x && fresh y)
    let (n, ⟨.rp, _⟩ :: rest) ← integer ts | none
    return (.global x y n, ← endStmt rest)
  | ⟨.word x, _⟩ :: ⟨.eq, _⟩ :: ts => do
    guard (fresh x)
    let (e, rest) ← expr ts
    return (.set x e, ← endStmt rest)
  | ts => do
    let (e, rest) ← expr ts
    return (.observe e, ← endStmt rest)

end Parse
end JsProof.Test262.Runtime
