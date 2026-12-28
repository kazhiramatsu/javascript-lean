import Test262ReferenceDeleteRun

/-!
The reader retains the declaration choice and expected deletion result. Every typeof and diagnostic expression is checked at its original position. The final expected type of the deleted binding is input data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceDelete
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual boolean)

abbrev Tokens := RelationOrder.Tokens

def lex := RelationOrder.lex

structure Program where
  form : Form
  deleted : Bool
  post : Text
  deriving Lean.ToExpr, DecidableEq

namespace Read

def diagnostic (suffix : List Runtime.Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "throw"] ts
  noLine t
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc] (← take suffix t)

def semi := take [.semi]

def direct (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "this",.dot,.word "y",.eq,.number 1,.semi] ts
  let t ← take [.word "if",.lp,.lp,.word "delete",.word "this",.dot,.word "y",.rp] t
  let (gone,t) ← boolean (← notEqual t)
  let t ← diagnostic [.plus,.lp,.lp,.word "delete",.word "this",.dot,.word "y",.rp,.rp] t
  let t ← take [.word "if",.lp,.word "this",.dot,.word "y"] (← semi t)
  let t ← take [.word "undefined"] (← notEqual t)
  pure (⟨.direct,gone,undef⟩,← diagnostic [.plus,.lp,.word "this",.dot,.word "y",.rp] t)

def declareVar (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "y",.eq,.number 1,.semi,.word "var",.word "result",
    .eq,.word "delete",.word "y",.semi,.word "if",.lp,.word "result"] ts
  let t ← diagnostic [.plus,.word "result"] t
  let t ← take [.word "if",.lp,.word "y"] (← semi t)
  let t ← take [.number 1] (← notEqual t)
  pure (⟨.declared,false,undef⟩,← diagnostic [.plus,.lp,.word "y",.rp] t)

def typeTest (x : String) :=
  take [.word "if",.lp,.word "typeof",.lp,.word x,.rp]

def failType (x : String) (ts : Tokens) : Option Tokens := do
  semi (← diagnostic [.plus,.lp,.word "typeof",.lp,.word x,.rp,.rp] ts)

def binding : Tokens → Bool × Tokens
  | .standard ⟨.word "var",_⟩::t => (true,t)
  | t => (false,t)

def aliases (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.str undef] (← notEqual (← typeTest "__ref" ts))
  let t ← take [.word "var",.word "obj",.eq,.word "new",.word "Object",.lp,.rp,.semi]
    (← failType "__ref" t)
  let (bound,t) := binding t
  let t ← take [.word "__ref",.eq,.word "obj",.semi] t
  let t ← take [.same,.str undef] (← typeTest "__ref" t)
  let t ← take [.word "if",.lp,.word "delete",.word "__ref"] (← semi (← diagnostic [] t))
  let (deleted,t) ← boolean (← notEqual t)
  let t ← semi (← diagnostic [.plus,.lp,.word "delete",.word "__ref",.rp] t)
  let (post,t) ← string (← notEqual (← typeTest "__ref" t))
  let t ← take [.str object] (← notEqual (← typeTest "obj" (← failType "__ref" t)))
  pure (⟨.alias bound,deleted,post⟩,← failType "obj" t)

def script : Tokens → Option (Program × Tokens)
  | .standard ⟨.word "this",line⟩::t => direct (.standard ⟨.word "this",line⟩::t)
  | .standard ⟨.word "var",line⟩::t => declareVar (.standard ⟨.word "var",line⟩::t)
  | t => aliases t

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,seen,ok⟩ := unpack ok
    cases t <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl

end JsProof.Test262.ReferenceDelete
