import Test262SmClassArrowBind

/-!
Lexical declarations, assignments into enclosing let bindings, stored arrows and their exact invocation and assertion sites. Check both the owner and all lexical references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassArrow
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

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)

abbrev lex := SmClassEval.lex
abbrev scheme := SmClassEval.scheme
abbrev piece := SmClassEval.piece

inductive Site where
  | inside
  | shared (alias : String)
  | escape (className : String)
  deriving Lean.ToExpr

structure Program where
  reader : String
  site : Site
  deriving Lean.ToExpr

def Site.name : Site → Option String
  | .escape name => some name
  | _ => none

def Distinct (p : Program) : Prop :=
  match p.site with
  | .inside => True
  | .shared x | .escape x => p.reader ≠ x

def separated (p : Program) : Bool :=
  match p.site with
  | .inside => true
  | .shared x | .escape x => decide (p.reader ≠ x)

theorem distinct_iff {p} : separated p = true ↔ Distinct p := by
  cases p with
  | mk r site =>
    cases site with
    | inside => exact ⟨fun _ => trivial,fun _ => rfl⟩
    | _ => exact decide_eq_true_iff

def id : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::t => do guard (lower x);pure (x,t)
  | _ => none

def declared (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← id (← take [.word "let"] t)
  pure (x,← take [.semi] t)

def closure (code : Code) (t : Tokens) : Option Tokens := do
  let t ← take [.eq] t
  let parens := (take [.lp,.lp] t).isSome
  let t ← if parens then take [.lp] t else some t
  let t ← take [.arrow] (← tight (← take [.lp,.rp] t))
  let t ← match code with
    | .read => take [.word "this"] t
    | .construct => take [.word "super",.lp,.rp] t
  if parens then take [.rp,.semi] t else take [.semi] t

def throws (fn : String) :=
  take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.word fn,.rp,.semi]

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def internal (ts : Tokens) : Option Program := do
  let (x,t) ← id (← take [.word "let"] (← SmClassEval.header ts))
  let t ← closure .read t
  if let some u := take [.word "let"] t then
    let (y,u) ← id u
    let u ← same (← throws x (← closure .construct u))
    let [] ← take [.word y,.lp,.rp,.comma,.word x,.lp,.rp,.rp,.semi,.rc,.rc,.lp,.rp,.semi] u | none
    return ⟨x,.shared y⟩
  let t ← same (← take [.word "super",.lp,.rp,.semi] (← throws x t))
  let [] ← take [.word x,.lp,.rp,.comma,.word "this",.rp,.semi,.rc,.rc,.lp,.rp,.semi] t | none
  pure ⟨x,.inside⟩

def escaped (ts : Tokens) : Option Program := do
  let (x,t) ← declared ts
  let (k,t) ← id (← take [.word "class"] t)
  let t ← closure .read (← take [.word x] (← SmClassEval.header t))
  let t ← same (← take [.word "super",.lp,.rp,.semi,.rc,.rc] t)
  let [] ← take [.word "new",.word k,.lp,.rp,.comma,.word x,.lp,.rp,.rp,.semi] t | none
  pure ⟨x,.escape k⟩

def parse (ts : Tokens) : Option Program := do
  let p ← if let some t := take [.word "new",.word "class"] ts then
    internal t else escaped ts
  guard (separated p)
  pure p

end JsProof.Test262.SmClassArrow
