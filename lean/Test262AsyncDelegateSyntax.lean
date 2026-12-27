import Test262BindingLex

/-!
A closed async generator delegates to an ordinary object. The descriptor
tree uses fresh ordinary identities, two well-known symbols and literal
non-callable values. Source labels and private spellings cannot come from
untrusted object code.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Values (Text)
open Destructuring.Read (take)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll
abbrev Reader := Destructuring.Reader

inductive Atom where
  | undef
  | null
  | flag (value : Bool)
  | num (value : Nat)
  | text (value : Text)
  | symbol (id : Nat)
  | empty
  deriving Lean.ToExpr, DecidableEq

inductive Body where
  | raises
  | trap
  | count (undef : Bool)
  | literal (value : Atom)
  | iterator
  | result
  deriving Lean.ToExpr, DecidableEq

inductive Member where
  | absent
  | data (value : Atom)
  | getter (body : Body)
  | method (body : Body)
  deriving Lean.ToExpr, DecidableEq

structure Fields where
  sync : Member := .absent
  asynchronous : Member := .absent
  next : Member := .absent
  thenKey : Member := .absent
  done : Member := .absent
  value : Member := .absent
  deriving Lean.ToExpr, DecidableEq

structure Setup where
  calls : Bool
  reason : Bool
  poisoned : Bool
  fields : Fields
  deriving Lean.ToExpr, DecidableEq

inductive Form where
  | declaration
  | expression (named : Bool)
  | object
  | classMethod (expression isStatic hidden : Bool)
  deriving Lean.ToExpr, DecidableEq

inductive Expected where
  | typeError
  | reason
  deriving Lean.ToExpr, DecidableEq

inductive Observer where
  | reject (kind : Expected) (calls : Option Nat)
  | yieldValue (value : Nat)
  deriving Lean.ToExpr, DecidableEq

structure Program where
  setup : Setup
  form : Form
  observer : Observer
  expectedCount : Nat
  deriving Lean.ToExpr, DecidableEq

def atom : Reader Atom
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.number n,_⟩ :: ts => some (.num n,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.empty,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "asyncIterator",_⟩ :: ts => some (.symbol 0,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "iterator",_⟩ :: ts => some (.symbol 1,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ts => some (.symbol 2,ts)
  | _ => none

def raiseReason (declared : Bool) : Tokens → Option Tokens
  | ⟨.word "throw",_⟩ :: ⟨.word "reason",false⟩ :: ts =>
    if declared then take [.semi] ts else none
  | _ => none

def raiseTest : Tokens → Option Tokens
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: ts => some ts
  | _ => none

def returning : Tokens → Option Tokens
  | ⟨.word "return",_⟩ :: ⟨k,false⟩ :: ts => some (⟨k,false⟩ :: ts)
  | _ => none

def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩ :: ts => some ts
  | _ => none

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

theorem throw_newline (declared : Bool) (rest : Tokens) (line : Bool) :
    raiseReason declared (⟨.word "throw",line⟩ :: ⟨.word "reason",true⟩ :: rest) = none := rfl

theorem return_newline (k : Runtime.Lexeme) (rest : Tokens) (line : Bool) :
    returning (⟨.word "return",line⟩ :: ⟨k,true⟩ :: rest) = none := rfl

end JsProof.Test262.AsyncDelegate
