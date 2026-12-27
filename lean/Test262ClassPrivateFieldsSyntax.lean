import Test262ClassPrivateMembers
import Test262ClassPrivateBaseCatch
import ObjectClassSchedule

/-!
Private fields in optional chains, initializers and computed names.
Optional chaining requires a single contiguous punctuator with no
immediately following decimal digit. A slash only denotes division in
the one supported initializer grammar. Comments remain lexical trivia.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

abbrev Tokens := Runtime.Tokens
abbrev World := Classes.Store

inductive Argument where
  | instanceC | holder | fresh | undef | null
  deriving Repr, Lean.ToExpr

inductive Expect where
  | same (value : Datum)
  | type
  deriving Repr, Lean.ToExpr

inductive Command where
  | bind (declare fresh : Bool)
  | check (arg : Argument) (expected : Expect)
  deriving Repr, Lean.ToExpr

structure Chain where
  expression : Bool
  nested : Bool
  initial : Datum
  steps : List Command
  deriving Repr, Lean.ToExpr

structure Ratio where
  expression : Bool
  initial : Datum
  divisor : Nat
  checks : List Assertion
  expected : Datum
  returned : Datum
  result : Datum
  deriving Repr, Lean.ToExpr

inductive Element where
  | privateField (value : Datum)
  | getter
  | method
  deriving Repr, Lean.ToExpr

structure Early where
  global : Bool
  before : Bool
  member : Element
  initial : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | chain (c : Chain)
  | ratio (q : Ratio)
  | early (p : Early)
  deriving Repr, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'?'::'.'::tail => do
    guard (!(tail.head?.any digit))
    return ⟨.word "?.",line⟩ :: (← scan n false tail)
  | n+1,line,'#'::tail => do
    guard (tail.head?.any idStart)
    return ⟨.word "#",line⟩ :: (← scan n false tail)
  | n+1,line,c::rest => do
    if c == '/' && !(rest.head?.any fun x => x == '/' || x == '*' || x == '=') then
      return ⟨.word "/",line⟩ :: (← scan n false rest)
    if digit c then
      let (tokens,tail) ← ObjectBox.Scanner.numeric c rest
      return ObjectBox.Scanner.emit line tokens (← scan n false tail)
    let (part,tail) ← Runtime.Lex.read false line c rest
    return part.emit line (← scan n part.after tail)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported private access"
  | some t => .ok t

def Chain.label (c : Chain) := if c.nested then "f" else "m"
def Chain.fn (c : Chain) := if c.nested then "method" else "access"

def Element.label : Element → String
  | .method => "m"
  | _ => "f"

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)
open ClassPrivateMembers.Read (literal expected)

def throws := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def field (label : String) (t : Tokens) : Option (Datum × Tokens) := do
  let (v,t) ← literal (← take [.word "#",.word label,.eq] t)
  return (v,← take [.semi] t)

def argument : Reader Argument
  | ⟨.word "c",_⟩::t => some (.instanceC,t)
  | ⟨.word "o",_⟩::t => some (.holder,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.fresh,t)
  | _ => none

def invocation (nested : Bool) (t : Tokens) : Option (Argument × Tokens) := do
  let prefixTokens := if nested then [Lexeme.word "c",.dot,.word "method",.lp]
    else [.word "C",.dot,.word "access",.lp]
  let (arg,t) ← argument (← take prefixTokens t)
  return (arg,← take [.rp] t)

def bind (t : Tokens) : Option (Command × Tokens) := do
  let decl := take [.word "let"] t
  let t ← take [.word "o",.eq,.lc,.word "c",.colon] (decl.getD t)
  let fresh := take [.word "new",.word "Object",.lp,.rp] t
  let t ← match fresh with
    | some t => some t
    | none => take [.word "c"] t
  return (.bind decl.isSome fresh.isSome,← take [.rc,.semi] t)

def command (nested : Bool) (t : Tokens) : Option (Command × Tokens) := do
  if let some t := same t then
    let (arg,t) ← invocation nested t
    let (d,t) ← expected t
    return (.check arg (.same d),t)
  if let some t := throws t then
    let (arg,t) ← invocation nested t
    return (.check arg .type,← assertionEnd (← take [.semi,.rc] t))
  bind t

def commands (nested : Bool) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (cmd,t) ← command nested t
    return cmd :: (← commands nested n t)

def chain (t : Tokens) : Option Program := do
  let (expression,t) ← ClassPrivateMembers.Read.start t
  let nested := (take [.word "#",.word "f"] t).isSome
  let label := if nested then "f" else "m"
  let (d,t) ← field label t
  let fn : List Lexeme := if nested then [.word "method",.lp,.word "o",.rp,.lc]
    else [.word "static",.word "access",.lp,.word "obj",.rp,.lc]
  let t ← take (fn ++ [.word "return"]) t
  sameLine t
  let body : List Lexeme := if nested then [.word "o",.word "?.",.word "c",.dot]
    else [.word "obj",.word "?."]
  let t ← take (body ++ [.word "#",.word label,.semi,.rc]) t
  let t ← ClassPrivateMembers.Read.finish expression t
  let t ← take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] t
  let cmds ← commands nested 16 t
  guard (cmds.any fun | .check .. => true | _ => false)
  return .chain ⟨expression,nested,d,cmds⟩
end Read
end JsProof.Test262.ClassPrivateFields
