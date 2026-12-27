import ObjectToPrimitiveLaws
import Test262ArraySearch

/-! A closed Script profile for effects in array search. Function bodies
can mutate declared locals, write or remove data, and finish abruptly.
One level of nested definition inside a getter is admitted. No function
can invoke arbitrary user code, replace an intrinsic, or use eval. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values

abbrev Term := SearchScripts.Term
abbrev Property := SearchScripts.Property

inductive Fault where
  | typeError | rangeError | testError | error
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | assign (name : String) (v : Term)
  | increment (name : String)
  | write (base : Term) (key : Property) (v : Term)
  | remove (base : Term) (key : Property)
  | rejectIf (name : String) (failure : Fault)
  deriving Repr, Lean.ToExpr

inductive End where
  | normal (v : Term)
  | receiver
  | choose (name : String) (yes no : Term)
  | fail (failure : Fault)
  deriving Repr, Lean.ToExpr

structure Program where
  actions : List Action
  result : End
  deriving Repr, Lean.ToExpr

inductive HookName where
  | valueOf | stringify
  deriving Repr, DecidableEq, Lean.ToExpr

def HookName.key : HookName → Key
  | .valueOf => Conversion.valueOfKey
  | .stringify => Conversion.toStringKey

abbrev Methods := List (HookName × Program)

inductive Body where
  | simple (program : Program)
  | object (methods : Methods)
  | install (base : Term) (key : Key) (getter : Program) (config : Option Bool) (thenRun : Program)
  deriving Repr, Lean.ToExpr

inductive Member where
  | getter (body : Body)
  | setter
  | data (v : Term)
  deriving Repr, Lean.ToExpr

structure Definition where
  base : Term
  key : Key
  member : Member
  configurable : Option Bool
  deriving Repr, Lean.ToExpr

inductive Item where
  | term (a : Term)
  | methods (hooks : Methods)
  | function
  | child
  deriving Repr, Lean.ToExpr

inductive Input where
  | basic (b : SearchScripts.Input)
  | item (a : Item)
  | record (entries : List (Key × Item))
  | construct (items : List Item)
  deriving Repr, Lean.ToExpr

structure Call where
  method : ArraySearch.Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Repr, Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | search (c : Call)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (fresh : Bool) (id : String) (expr : Expr)
  | uninitialized (id : String)
  | write (base : Term) (property : Property) (expr : Expr)
  | define (property : Definition)
  | setPrototype (prototype : String)
  | setMethod (base : Term) (name : HookName) (method : Program)
  | skip (c : Call)
  | same (negate : Bool) (left right : Expr)
  | truth (expr : Expr)
  | throws (failure : Fault) (c : Call)
  deriving Repr, Lean.ToExpr

def localName (s : String) : Bool :=
  SearchScripts.localName s ||
  ["stepTwoOccurs","stepThreeOccurs","stepFiveOccurs","preIterVisible","elementThirdAccessed",
    "elementFifthAccessed","elementFirstAccessed","proto","childOne","childTwo"].contains s

private inductive Mode where
  | code | line | block

-- Preserve byte offsets. An original arrow is rejected so the two-byte
-- postfix token ++ can occupy the existing arrow slot, including its
-- no-LineTerminator condition. Comments and quoted strings are opaque.
private def rewrite : Nat → Mode → List Char → List Char → Option String
  | _, .block, [], _ => none
  | _, _, [], acc => some (String.ofList acc.reverse)
  | 0, _, _ :: _, _ => none
  | n+1, .line, c :: cs, acc =>
    if c = '\n' ∨ c = '\r' then rewrite n .code cs (c :: acc)
    else rewrite n .line cs (' ' :: acc)
  | n+1, .block, '*' :: '/' :: cs, acc => rewrite n .code cs (' ' :: ' ' :: acc)
  | n+1, .block, c :: cs, acc =>
    rewrite n .block cs ((if c = '\n' ∨ c = '\r' then c else ' ') :: acc)
  | n+1, .code, '/' :: '/' :: cs, acc => rewrite n .line cs (' ' :: ' ' :: acc)
  | n+1, .code, '/' :: '*' :: cs, acc => rewrite n .block cs (' ' :: ' ' :: acc)
  | n+1, .code, '+' :: '+' :: cs, acc => rewrite n .code cs ('>' :: '=' :: acc)
  | _, .code, '>' :: _, _ => none
  | n+1, .code, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,rest) ← Text.quoted c cs
      rewrite n .code rest ((cs.take (cs.length - rest.length)).reverse ++ c :: acc)
    else rewrite n .code cs (c :: acc)

def boundaries : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => boundaries ts

def prepare (body : String) : Result String := do
  let cs := bytes body
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII Script"
  let some source := rewrite cs.length .code cs [] | reject "syntax" "invalid effect source"
  return source

def lexAll (body : String) : Result Lex.Tokens := do
  let source ← prepare body
  let ts ← SearchScripts.lexAll source
  if !boundaries ts then reject "syntax" "line break after return"
  return ts

-- Each pass has its own small kernel equality. No intermediate
-- spelling or token stream can be substituted without passing both
-- the preceding and following stage.
theorem lex_stages {body source : String} {masked : String × List Lex.Slot}
    {plain : Source.Tokens} {ts : Lex.Tokens}
    (replaced : prepare body = .ok source)
    (mask : Lex.prepare source = .ok masked)
    (scanned : Assignments.lexAll masked.1 = .ok plain)
    (restored : Lex.restore masked.2 plain = .ok ts)
    (lines : boundaries ts = true) : lexAll body = .ok ts := by
  have search := SearchScripts.lex_stages mask scanned restored
  unfold lexAll
  rw [replaced]
  change (SearchScripts.lexAll source >>= _) = _
  rw [search]
  simp only [bind,Except.bind,lines]
  rfl

end JsProof.Test262.SearchEffects
