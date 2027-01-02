import Lean.Elab.Deriving.ToExpr

/- The closed, strict module fragment. Offsets are zero-based UTF-8 bytes.
   Source and contract parsers use disjoint expression languages. -/
set_option backward.match.sparseCases false

namespace JsProof

structure Diagnostic where
  code : String
  message : String
  offset : Option Nat := none
  file : Option String := none
  deriving Repr

abbrev Result := Except Diagnostic

def reject (code message : String) (offset : Option Nat := none) : Result α :=
  .error ⟨code, message, offset, none⟩

/-- Preserve the owning file on a failed import or declaration. An
offset by itself is ambiguous when two modules have the same layout. -/
def atModule (file : String) (r : Result α) : Result α :=
  match r with
  | .ok a => .ok a
  | .error d => .error {d with file := some file}

-- Use the byte sequence literally. Non-ASCII bytes cannot form tokens.
def bytes (s : String) := s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)

scoped instance (priority := high) : BEq Char := ⟨fun x y => decide (x = y)⟩
scoped instance (priority := high) : BEq String := ⟨fun x y => decide (x = y)⟩

def Diagnostic.inFunction (d : Diagnostic) (name : String) : Diagnostic :=
  let cs := bytes name
  match cs.dropWhile (· != ':') with
  | ':'::':'::_ => {d with file := some (String.ofList (cs.takeWhile (· != ':')))}
  | _ => d

def whitespace (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def digit (c : Char) := '0' ≤ c && c ≤ '9'
def idStart (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  c == '_' || c == '$'
def idPart (c : Char) := idStart c || digit c

def identifier (s : String) : Bool :=
  match bytes s with
  | [] => false
  | c :: cs => idStart c && cs.all idPart && ![
      "arguments", "eval", "await", "yield", "let", "static", "implements", "interface",
      "package", "private", "protected", "public", "enum", "break", "case", "catch",
      "class", "const", "continue", "debugger", "default", "delete", "do", "else",
      "export", "extends", "false", "finally", "for", "function", "if", "import", "in",
      "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true",
      "try", "typeof", "var", "void", "while", "with"].contains s

-- No leading zero, separators, base prefixes or implicit numeric conversion.
def decimalBigInt (cs : List Char) : Option Int := do
  let 'n' :: rev := cs.reverse | none
  let ds := rev.reverse
  let first :: rest := ds | none
  guard (ds.all digit && (first != '0' || rest.isEmpty))
  return Int.ofNat (ds.foldl (fun v c => v * 10 + (c.toNat - 48)) 0)

def signedBigInt : List Char → Option Int
  | '-' :: cs => (decimalBigInt cs).map (-·)
  | cs => decimalBigInt cs

inductive Kind where
  | bigint | boolean
  deriving Repr, BEq, Lean.ToExpr, Inhabited

inductive Value where
  | big (i : Int)
  | boolean (b : Bool)
  deriving Repr, BEq, Lean.ToExpr, Inhabited, DecidableEq

def Value.kind : Value → Kind
  | .big _ => .bigint
  | .boolean _ => .boolean

def Value.truth : Value → Bool
  | .big i => decide (i ≠ 0)
  | .boolean b => b

def Value.eqv : Value → Value → Bool
  | .big i, .big j => decide (i = j)
  | .boolean b, .boolean c => b == c
  | _, _ => false

inductive Completion where
  | ret (v : Value)
  | rangeError
  deriving Repr, BEq, Lean.ToExpr, Inhabited, DecidableEq

inductive Op where
  | add | sub | mul | div | eq | andOp | orOp
  deriving Repr, BEq, Lean.ToExpr, Inhabited

inductive Expr where
  | lit (v : Value)
  | var (name : String) (pos : Nat)
  | neg (arg : Expr)
  | bin (op : Op) (lhs rhs : Expr)
  | cond (test yes no : Expr)
  | bind (name : String) (pos : Nat) (init body : Expr)
  | call (name : String) (pos : Nat) (args : List Expr)
  deriving Repr, BEq, Lean.ToExpr, Inhabited

structure Decl where
  name : String
  offset : Nat
  exported : Bool
  params : List String
  body : Expr
  deriving Repr, BEq, Lean.ToExpr, Inhabited

inductive Formula where
  | lit (v : Value)
  | arg (idx : Nat)
  | ne (a b : Formula)
  | truncDiv (a b : Formula)
  | ite (p yes no : Formula)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  deriving Repr, BEq, Lean.ToExpr, Inhabited

inductive Post where
  | ret (v : Formula)
  | rangeError
  deriving Repr, BEq, Lean.ToExpr, Inhabited

structure Function extends Decl where
  domain : List Kind
  pre : Formula
  post : Post
  deriving Repr, BEq, Lean.ToExpr, Inhabited

abbrev Program := List Function

def lookup (p : Program) (name : String) : Option Function :=
  p.find? (fun f => f.name == name)

end JsProof
