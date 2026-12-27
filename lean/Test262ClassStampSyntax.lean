import Test262Class
import Test262ClassElements
import Test262RealmNames

/-!
Private-element installation on a receiver chosen by a base constructor.
The profile permits one base layer plus one derived layer, including
return overrides, a callback before super returns, and a proxy installed
either around an existing instance or while constructing a derived one.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

abbrev Tokens := Classes.Tokens

-- The shared class lexer has no brackets. Reserve two otherwise invalid
-- tokens for the grammar of compareArray and obj[prop]. The fallback
-- path is restricted to ASCII with no comments, escapes or templates.
def brackets : Option Char → List Char → List Char
  | _, [] => []
  | none, '[' :: rest => '!' :: brackets none rest
  | none, ']' :: rest => '*' :: brackets none rest
  | none, c :: rest =>
    c :: brackets (if c == '\'' || c == '"' then some c else none) rest
  | some q, c :: rest =>
    c :: brackets (if c == q then none else some q) rest

def lexAll (s : String) : Result Tokens :=
  match Classes.lexAll s with
  | .ok ts =>
    if ts.any (fun t => t.kind == .bang || t.kind == .times) then
      reject "unsupported-token" "reserved token"
    else .ok ts
  | .error err =>
    if (bytes s).any (fun c => c.toNat ≥ 128 || c == '!' || c == '*' ||
      c == '/' || c == '\\' || c.toNat == 96) then .error err
    else Classes.lexAll (String.ofList (brackets none (bytes s)))

structure Setup where
  throwing : Option String := none
  cell : Option String := none
  writing : Option String := none
  history : Option String := none
  deriving Repr, DecidableEq, Lean.ToExpr

def Setup.start (s : Setup) : Datum := if s.writing.isSome then .flag false else .undef

def Setup.names (s : Setup) : List String :=
  s.throwing.toList ++ s.cell.toList ++ s.writing.toList ++ s.history.toList

inductive Ctor where
  | implicit
  | returnsArgument
  | beforeReturn (name : String)
  | capture (key : String)
  | logProxy
  | forward (withArg : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Decl where
  spec : ClassDecl
  ctor : Ctor
  deriving Repr, DecidableEq, Lean.ToExpr

structure New where
  target : String
  argument : Option String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  target : String
  method : String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | localRef (name : String)
  | field (target key : String)
  | call (q : Call)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Test where
  | make (q : New)
  | call (q : Call)
  | declare (cl : Decl) (unreachable : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ErrorKind where
  | typeError | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Cmd where
  | emptyObject (name : String)
  | wrap (name target : String)
  | make (name : Option String) (q : New)
  | assign (target key : String) (value : Datum)
  | save (name : String) (q : Call)
  | same (expr : Expr) (expected : Datum)
  | owns (target : String) (name : Text)
  | catches (kind : ErrorKind) (test : Test)
  | log (keys : List Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  setup : Setup
  decls : List Decl
  cmds : List Cmd
  deriving Repr, DecidableEq, Lean.ToExpr

def Cmd.binding : Cmd → Option String
  | .make name _ => name
  | .emptyObject name | .wrap name _ | .save name _ => some name
  | _ => none

def Cmd.assertion : Cmd → Bool
  | .same .. | .owns .. | .catches .. | .log _ => true
  | _ => false

def Cmd.logs : Cmd → Bool
  | .log _ => true
  | _ => false

def Program.logs (p : Program) : Bool := p.cmds.any Cmd.logs

def distinct : List String → Bool
  | [] => true
  | x :: rest => !rest.contains x && distinct rest

def Cmd.localClass : Cmd → Bool
  | .catches _ (.declare ..) => true
  | _ => false

def Program.valid (p : Program) : Bool :=
  (!p.decls.isEmpty || p.cmds.any Cmd.localClass) && p.cmds.any Cmd.assertion &&
    p.logs == p.setup.history.isSome &&
    distinct (p.setup.names ++ p.decls.map (fun d => d.spec.name) ++ p.cmds.filterMap Cmd.binding)

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩
end JsProof.Test262.Classes.Stamp
