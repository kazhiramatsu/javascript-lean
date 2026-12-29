import Test262DefaultsSyntax
import Test262GlobalNames
import ObjectModel

/-!
A strict or sloppy Script can inspect restricted property descriptors,
exercise the pinned property helper, compare accessor identities, inspect
a named well-known intrinsic and try actual reads and writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

abbrev V := Objects.Value
abbrev Tokens := Runtime.Tokens
abbrev Kind := Runtime.Lexeme
abbrev Reader := Defaults.Reader

def ascii (s : String) : Text := (bytes s).map Char.toNat
-- Direct acquisition must contain an unescaped strict directive.
-- An escaped spelling elsewhere is conservatively excluded if a
-- directive candidate is present.
def lexAll (s : String) : Result Tokens := do
  let ts ← Defaults.lexAll s
  if (bytes s).contains '\\' && ts.any (fun t => decide (t.lexeme = .str (ascii "use strict"))) then
    reject "syntax" "escaped strict arguments directive"
  else return ts

def intrinsicName := ascii "%ThrowTypeError%"

inductive Name where
  | caller | arguments
  deriving Repr, Lean.ToExpr, DecidableEq

def Name.key : Name → Key
  | .caller => .string (ascii "caller")
  | .arguments => .string (ascii "arguments")

inductive Side where
  | getter | setter
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Term where
  | field (obj : String) (side : Side) (typeof : Bool)
  | binding (x : String)
  | literal (s : Text)
  deriving Repr, Lean.ToExpr

inductive Access where
  | get
  | setFunction (localName : String)
  | setArguments
  deriving Repr, Lean.ToExpr

inductive Command where
  | capture (x : String) (k : Name)
  | verify (k : Name) (enumerable configurable restore : Bool)
  | same (x y : Term)
  | unmapped (x : String)
  | collect (x param : String)
  | whenReady (x : String) (a b : Term)
  | access (k : Name) (op : Access)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same .. | .verify .. | .access .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

theorem unpack {m : Option α} {k : α → Option β} {r}
    (ok : (m >>= k) = some r) : ∃ x, m = some x ∧ k x = some r := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem repack {m : Option α} {k : α → Option β} {r x}
    (hit : m = some x) (ok : k x = some r) : (m >>= k) = some r := by
  rw [hit]; exact ok

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b with | false => cases ok | true => rfl

theorem trust {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  cases ok; rfl
end JsProof.Test262.ThrowType
