import Test262SmSuperSpreadRead
import Test262ClassStaticSetup


/-!
The ordinary literal constructor is extracted independently of position. Computed ['constructor'] retains its place in the ordered property list. No fields, extends clauses, private names or decorators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
def same (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t
def endCheck (t : Tokens) := do finish (← take [.rp] t)
open SmSuperDispatch (number)

open Objects.Iteration

def choice : Lexeme := .word "#?"
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '?' then some (.symbol choice,cs) else SmSuperSpread.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

inductive Body where
  | empty
  | literal (n : Nat)
  | poison (msg : Text)
  deriving Lean.ToExpr, DecidableEq

structure Entry where
  shared : Bool
  kind : ClassStatic.Kind
  name : String
  code : Body
  deriving Lean.ToExpr, DecidableEq

inductive Constructor where
  | empty
  | record (expected : Option Nat)
  deriving Lean.ToExpr, DecidableEq

def Constructor.arity : Constructor → Nat
  | .record (some _) => 1
  | _ => 0

structure Definition where
  ctor : Option Constructor
  entries : List Entry
  deriving Lean.ToExpr, DecidableEq

def Definition.arity (d : Definition) := d.ctor.elim 0 Constructor.arity

-- Single-digit numeric keys are already in the exact decimal representation.
def digit : Nat → Option String
  | 0 => some "0" | 1 => some "1" | 2 => some "2" | 3 => some "3" | 4 => some "4"
  | 5 => some "5" | 6 => some "6" | 7 => some "7" | 8 => some "8" | 9 => some "9"
  | _ => none

theorem digit_index : ∀ n s, digit n = some s → key s = Assign.indexKey n
  | 0,_,ok => by cases ok; rfl
  | 1,_,ok => by cases ok; rfl
  | 2,_,ok => by cases ok; rfl
  | 3,_,ok => by cases ok; rfl
  | 4,_,ok => by cases ok; rfl
  | 5,_,ok => by cases ok; rfl
  | 6,_,ok => by cases ok; rfl
  | 7,_,ok => by cases ok; rfl
  | 8,_,ok => by cases ok; rfl
  | 9,_,ok => by cases ok; rfl
  | _+10,_,ok => by cases ok

def keyToken : Tokens → Option (String × Tokens)
  | ⟨.number n,_⟩::t => do pure (← digit n,t)
  | ⟨.word x,_⟩::t => do guard (x ≠ "constructor" ∧ x ≠ "#..." ∧ x ≠ "#?"); pure (x,t)
  | _ => none

def methodBody (t : Tokens) : Option (Body × Tokens) := do
  if let some u := take [.rc] t then return (.empty,u)
  if let some u := take [.word "return"] t then
    let (n,u) ← number (← tight u)
    return (.literal n,← take [.rc] (← finish u))
  let u ← tight (← take [.word "throw"] t)
  let (s,u) ← textToken (← take [.word "new",.word "Error",.lp] u)
  pure (.poison s,← take [.rc] (← finish (← take [.rp] u)))


def header (t : Tokens) : ClassStatic.Kind × Tokens :=
  if let some u := take [.word "get"] t then (.getter,u)
  else if let some u := take [.word "set"] t then (.setter,u)
  else if let some u := take [.star] t then (.generator,u)
  else (.method,t)

def propertyName (t : Tokens) : Option (String × Tokens) :=
  match take [.lb,.str (ascii "constructor"),.rb] t with
  | some u => some ("constructor",u)
  | none => keyToken t

def args (kind : ClassStatic.Kind) (t : Tokens) : Option Tokens :=
  if kind = .setter then (take [.word "x"] t <|> take [.word "v"] t) else pure t

def afterPrefix (shared : Bool) (kind : ClassStatic.Kind) (t : Tokens) : Option (Entry × Tokens) := do
  let (name,t) ← propertyName t
  guard (!shared || name != "prototype")
  let t ← take [.lp] t
  let t ← args kind t
  let (code,t) ← methodBody (← take [.rp,.lc] t)
  pure (⟨shared,kind,name,code⟩,t)

def member (t : Tokens) : Option (Entry × Tokens) :=
  match take [.word "static"] t with
  | some u => afterPrefix true (header u).1 (header u).2
  | none => afterPrefix false (header t).1 (header t).2


def constructor (t : Tokens) : Option (Constructor × Tokens) := do
  let t ← take [.lp] t
  if let some u := take [.rp,.lc,.rc] t then return (.empty,u)
  let (n,t) ← if let some u := take [.word "x",.rp,.lc] t then do
    let (n,u) ← number (← take [.word "x",.comma] (← same u))
    pure (some n,← endCheck u)
  else do pure (none,← take [.rp,.lc] t)
  let t ← finish (← take [.word "called",.eq,.word "true"] t)
  pure (.record n,← take [.rc] t)

def elements : Nat → Option Constructor → Tokens → Option (Definition × Tokens)
  | 0,_,_ => none
  | fuel+1,c,t => do
    if let some u := take [.rc] t then return (⟨c,[]⟩,u)
    if let some u := take [.word "constructor"] t then
      guard c.isNone
      let (k,u) ← constructor u
      return ← elements fuel (some k) u
    let (x,u) ← member t
    let (d,u) ← elements fuel c u
    pure ({d with entries := x::d.entries},u)

def definition (t : Tokens) := do
  elements 16 none (← take [.lc] t)

end JsProof.Test262.SmClassMembers
