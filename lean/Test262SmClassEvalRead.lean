import Test262SmClassLoopConstructor
import Test262SmStrictSyntaxCompile

/-!
The outer Script contains new expressions and class declarations. Each direct eval supplies cooked source, read again as an entire Script. Immediate arrows are parameterless and lexical. Name, call target and line restrictions are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

inductive Leaf where
  | read | typeofThis | superCall | superThenRead
  deriving Lean.ToExpr, DecidableEq

inductive Expr where
  | term (leaf : Leaf)
  | arrow (body : Expr)
  | direct (source : Text)
  deriving Lean.ToExpr

def expression : Nat → Tokens → Option (Expr × Tokens)
  | 0,_ => none
  | _+1,⟨.word "this",_⟩::t => some (.term .read,t)
  | _+1,⟨.word "typeof",_⟩::t => do pure (.term .typeofThis,← take [.word "this"] t)
  | _+1,⟨.word "super",_⟩::t => do pure (.term .superCall,← take [.lp,.rp] t)
  | _+1,⟨.word "eval",_⟩::t => do
    let (source,t) ← textToken (← take [.lp] t)
    pure (.direct source,← take [.rp] t)
  | n+1,t => do
    let t ← take [.arrow] (← tight (← take [.lp,.lp,.rp] t))
    let (inner,t) ← expression n t
    pure (.arrow inner,← take [.rp,.lp,.rp] t)

-- A nested eval is its own Script. The one two-statement form
-- evaluates the SuperCall before looking up this.
def scriptBody (ts : Tokens) : Option Expr := do
  if let some t := take [.word "super",.lp,.rp,.semi,.word "this"] ts then
    let [] ← finish t | none
    return .term .superThenRead
  let (e,t) ← expression 16 ts
  let [] ← finish t | none
  pure e

def decode (s : Text) := do scriptBody (← SmStrictSyntax.tokens s)

def Parsed (s : Text) (e : Expr) := ∃ ts, SmStrictSyntax.Spelled s ts ∧
  SmStrictSyntax.tokens s = some ts ∧ scriptBody ts = some e

theorem decode_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro ok
    obtain ⟨ts,scan,read⟩ := unpack ok
    exact ⟨ts,SmStrictSyntax.spelled scan,scan,read⟩
  · rintro ⟨_,_,scan,read⟩
    exact repack scan read

inductive Command where
  | expression (expr : Expr)
  | same (left right : Expr)
  deriving Lean.ToExpr

inductive Entry where
  | success (body : List Command)
  | unbound (name : Option String) (expr : Expr)
  deriving Lean.ToExpr

abbrev Program := List Entry

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (a,t) ← expression 16 t
    let (b,t) ← expression 16 (← take [.comma] t)
    pure (.same a b,← finish (← take [.rp] t))
  else
    let (e,t) ← expression 16 ts
    pure (.expression e,← finish t)

def commands : Nat → Tokens → Option (List Command × Tokens)
  | _,⟨.rc,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    let (xs,t) ← commands n t
    pure (x::xs,t)

def header := take [.word "extends",.word "class",.lc,.rc,.lc,
  .word "constructor",.lp,.rp,.lc]

def negative := take [.word "assert",.dot,.word "throws",.lp,
  .word "ReferenceError",.comma,.lp,.rp]

def only (t : Tokens) : Option (Expr × Tokens) := do
  let (e,t) ← expression 16 (← header t)
  pure (e,← take [.rc,.rc] (← finish t))

def named (used : List String) (ts : Tokens) : Option (Entry × Tokens) := do
  let ⟨.word name,_⟩::t ← take [.word "class"] ts | none
  guard (Classes.Derived.upper name && !used.contains name)
  let (e,t) ← only t
  let t ← take [.arrow,.word "new",.word name,.lp,.rp,.rp,.semi] (← tight (← negative t))
  pure (.unbound (some name) e,t)

def entry (used : List String) (t : Tokens) : Option (Entry × Tokens) := do
  if let some u := take [.word "new",.word "class"] t then
    let (ops,u) ← commands 24 (← header u)
    return (.success ops,← take [.rc,.lp,.rp,.semi] u)
  if let some u := negative t then
    let (e,u) ← only (← take [.arrow,.lc,.word "new",.word "class"] (← tight u))
    return (.unbound none e,← take [.rc,.rp,.semi] (← finish u))
  named used t

def entries : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,used,t => do
    let (e,t) ← entry used t
    let names := match e with
      | .unbound (some x) _ => x::used
      | _ => used
    pure (e::(← entries n names t))

def parse : Tokens → Option Program := entries 24 []

end JsProof.Test262.SmClassEval
