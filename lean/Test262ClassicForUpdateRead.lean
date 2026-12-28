import Test262ClassicForUpdateSeries
import Test262ClassicForLabelRead
import Test262ClassicForDeepBindings

/-!
Read compact arithmetic induction variables from the complete
guarded Script. Compound multiply, post-decrement and division are
lexical tokens. Line breaks cannot precede postfix operators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForUpdate
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight)
open ForInGuard (ne testError)
open ForOf (smallNumber initializeVar increment)
open GeneratorMeta (ascii)

open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '*','='::cs => some (.symbol (.word "*="),cs)
  | '-','-'::'>'::_ => none
  | '-','-'::cs => some (.symbol (.word "--"),cs)
  | '/','/'::cs => ClassicForLabel.piece line '/' ('/'::cs)
  | '/','*'::cs => ClassicForLabel.piece line '/' ('*'::cs)
  | '/','='::_ => none
  | '/',cs => some (.symbol (.word "/"),cs)
  | c,cs => ClassicForLabel.piece line c cs

def tokenize : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← tokenize n part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match tokenize (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "classicForUpdate" "unsupported arithmetic loop token"

inductive Prelude where
  | hoisted | arithmetic | asyncArrow | repeatedVar
  deriving Lean.ToExpr

structure Program where
  start : Prelude
  first : Job
  rest : List Job
  deriving Lean.ToExpr

def comparison (ts : Tokens) : Option (Test × Tokens) := do
  let ⟨.word op,_⟩::ts ← take [.word "i"] ts | none
  let (n,ts) ← smallNumber ts
  if op = "<" then pure (.numeric .lt n,ts)
  else
    guard (op = ">")
    pure (.numeric .gt n,ts)

def update (ts : Tokens) : Option (Update × Tokens) := do
  let ts ← take [.word "i"] ts
  match ts with
  | ⟨.increment,false⟩::rest => pure (.numeric .up,rest)
  | ⟨.word "--",false⟩::rest => pure (.numeric .down,rest)
  | ⟨.word "*=", _⟩::⟨.word "i",_⟩::rest => pure (.numeric .square,rest)
  | ⟨.word "*=", _⟩::rest =>
    let (factor,rest) ← smallNumber rest
    pure (.numeric (.scale factor),rest)
  | _ =>
    let rest ← take [.eq,.word "i",.word "/",.number 2] ts
    pure (.numeric .half,rest)

def verify (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (expected,ts) ← smallNumber (← take [.word "if",.lp,.word name,ne] ts)
  let ts ← testError [.plus,.word name] (← take [.rp] ts)
  pure (expected,ts)

def counted (hasJ : Bool) (ts : Tokens) : Option (Job × Tokens) := do
  let ts ← if hasJ then initializeVar "j" (.number 0) ts else some ts
  let (n,ts) ← smallNumber (← take [.word "for",.lp,.word "var",.word "i",.eq] ts)
  let (guard,ts) ← comparison (← take [.semi] ts)
  let (op,ts) ← update (← take [.semi] ts)
  let ts ← take [.rp,.lc] ts
  let ts ← if hasJ then increment "j" ts else some ts
  let (i,ts) ← verify "i" (← take [.rc] ts)
  let (goal,ts) ← if hasJ then do
      let (j,ts) ← verify "j" ts
      pure (Goal.both i j,ts)
    else pure (Goal.index i,ts)
  let task : Cycle := ⟨.start n hasJ,guard,if hasJ then .post else .blank,op⟩
  pure (⟨task,goal⟩,ts)

def later : Nat → Tokens → Option (List Job)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (j,ts) ← counted true ts
    pure (j::(← later n ts))

def numeric (ts : Tokens) : Option Program := do
  let (first,ts) ← counted false ts
  pure ⟨.arithmetic,first,← later 6 ts⟩

def doubleHead (ts : Tokens) : Option (Nat × Test × Nat × Tokens) := do
  let (i,ts) ← smallNumber (← take [.word "for",.lp,.word "var",.word "i",.eq] ts)
  let (relation,ts) ← comparison (← take [.semi] ts)
  let ts ← tight (← take [.semi,.word "i"] ts)
  let (factor,ts) ← smallNumber (← take [.increment,.rp,.lc,.word "i",.word "*="] ts)
  pure (i,relation,factor,← take [.semi] ts)

def doubled (ts : Tokens) : Option Program := do
  let (a,t1,m,ts) ← doubleHead ts
  let ts ← take [.word "break",.semi,.rc] ts
  let (expected,ts) ← verify "i" ts
  let (b,t2,k,ts) ← doubleHead ts
  let (bad,ts) ← smallNumber (← take [.word "if",.lp,.word "i",.same] ts)
  let ts ← testError [] (← take [.rp] ts)
  let [] ← take [.rc] ts | none
  let first : Cycle := ⟨.start a false,t1,.multiplyBreak m,.numeric .up⟩
  let last : Cycle := ⟨.start b false,t2,.multiplyGuard k bad,.numeric .up⟩
  pure ⟨.arithmetic,⟨first,.index expected⟩,[⟨last,.clear⟩]⟩

end JsProof.Test262.ClassicForUpdate
