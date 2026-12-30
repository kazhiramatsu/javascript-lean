import Test262SmSuperSpreadCtor
import Test262ClassBindingsEnvironment
import Test262SmClassEvalPath

/-!
Parse complete blocks, preserving anonymous versus named class expressions, immediate and delayed field reads and whether the value is used before and after rebinding. Direct eval retains its cooked string for a second complete parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

abbrev lex := SmClassEval.lex
abbrev scheme := SmClassEval.scheme
abbrev piece := SmClassEval.piece

inductive Form where
  | declared | named (name : String) | anonymous
  deriving Lean.ToExpr

def Form.binding (outer : String) : Form → Option String
  | .declared => some outer
  | .named name => some name
  | .anonymous => none

inductive Term where
  | name (x : String)
  | direct (source : Text)
  deriving Lean.ToExpr

def Term.dynamic : Term → Bool
  | .name _ => false
  | .direct _ => true

inductive Flow where
  | reference | once | again (aliasName : String)
  deriving Lean.ToExpr

structure Case where
  outer : String
  form : Form
  onClass : Bool
  deferred : Bool
  term : Term
  finish : Flow
  deriving Lean.ToExpr

abbrev Program := List Case

def scriptBody (t : Tokens) : Option String := do
  let (x,t) ← cls t
  let [] ← finish t | none
  pure x

def decode (s : Text) := do scriptBody (← SmStrictSyntax.tokens s)

def Parsed (s : Text) (x : String) :=
  ∃ t, SmStrictSyntax.Spelled s t ∧ SmStrictSyntax.tokens s = some t ∧ scriptBody t = some x

theorem decode_iff {s x} : decode s = some x ↔ Parsed s x := by
  constructor
  · intro ok
    obtain ⟨t,scan,read⟩ := unpack ok
    exact ⟨t,SmStrictSyntax.spelled scan,scan,read⟩
  · rintro ⟨_,_,scan,read⟩
    exact repack scan read

def term (t : Tokens) : Option (Term × Tokens) := do
  if let some u := take [.word "eval",.lp] t then
    let (s,u) ← textToken u
    pure (.direct s,← take [.rp] u)
  else
    let (name,t) ← cls t
    pure (.name name,t)

def header (t : Tokens) : Option (String × Form × Tokens) := do
  if let some u := take [.word "class"] t then
    let (name,u) ← cls u
    pure (name,.declared,← take [.lc] u)
  else
    let (outer,t) ← cls (← take [.word "let"] t)
    let t ← take [.eq,.word "class"] t
    if let some u := take [.lc] t then
      pure (outer,.anonymous,u)
    else
      let (inner,t) ← cls t
      pure (outer,.named inner,← take [.lc] t)

def field (t : Tokens) : Option (Bool × Bool × Term × Tokens) := do
  let stat := take [.word "static"] t
  let t ← take [.word "field",.eq] (stat.getD t)
  let arrow := take [.lp,.rp] t
  let t ← match arrow with
    | none => some t
    | some t => do take [.arrow] (← tight t)
  let (e,t) ← term t
  pure (stat.isSome,arrow.isSome,e,← take [.rc] (← finish t))

def assertion (stat delayed : Bool) (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← if stat then take [.word name] t else take [.word "new",.word name,.lp,.rp] t
  let t ← take [.dot,.word "field"] t
  let t ← if delayed then take [.lp,.rp] t else some t
  finish (← take [.comma,.word name,.rp] t)

def claims (expectError stat delayed : Bool) (name : String) (t : Tokens) :
    Option (Flow × Tokens) := do
  if expectError then
    pure (.reference,← finish (← take [.rc,.rp] t))
  else
    let t ← assertion stat delayed name t
    if let some u := take [.word "const"] t then
      let (aliasName,u) ← cls u
      guard (aliasName != name)
      let u ← finish (← take [.eq,.word name] u)
      let u ← finish (← take [.word name,.eq,.word "null"] u)
      pure (.again aliasName,← assertion stat delayed aliasName u)
    else pure (.once,t)

def block (t : Tokens) : Option (Case × Tokens) := do
  let t ← take [.lc] t
  let caught := take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] t
  let t ← match caught with
    | some t => do take [.arrow,.lc] (← tight t)
    | none => some t
  let (outer,form,t) ← header t
  let (stat,delayed,e,t) ← field t
  let t ← match form with
    | .declared => some ((take [.semi] t).getD t)
    | _ => finish t
  let (flow,t) ← claims caught.isSome stat delayed outer t
  pure (⟨outer,form,stat,delayed,e,flow⟩,← take [.rc] t)

def blocks : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t => do
    let (c,t) ← block t
    pure (c::(← blocks n t))

def parse (t : Tokens) : Option Program := do
  let (c,t) ← block t
  pure (c::(← blocks 11 t))

end JsProof.Test262.SmFieldBinding
