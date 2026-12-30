import Test262SmClassMembersNames

/-!
Eight declaration/expression trials with independent argument and SameValue expectations, or all five observations following one implicit base constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


abbrev lex := SmClassMembers.lex
abbrev piece := SmClassMembers.piece
abbrev scheme := SmClassMembers.scheme

structure Trial where
  name : String
  expression : Bool
  layout : Definition
  argument : Option Nat
  expected : Bool
  deriving Lean.ToExpr

structure Claims where
  ordinary : Nat
  generated : Nat
  shared : Nat
  answer : Nat
  deriving Lean.ToExpr

inductive Program where
  | explicit (trials : List Trial)
  | implicit (layout : Definition) (claims : Claims)
  deriving Lean.ToExpr

def binding (t : Tokens) : Option ((String × Bool) × Tokens) := do
  if let some u := take [.word "var"] t then
    let (id,u) ← cls u
    return ((id,true),← take [.eq,.word "class"] u)
  let (id,u) ← cls (← take [.word "class"] t)
  pure ((id,false),u)

def actual (t : Tokens) : Option (Option Nat × Tokens) := do
  if let some u := take [.rp] t then return (none,u)
  let (n,u) ← number t
  pure (some n,← take [.rp] u)

-- Recording constructor plus at most one other, uncalled, method.
def distractions : List Entry → Bool
  | [] => true
  | [⟨false,.method,key,.poison _⟩] => key == "constructor"
  | [⟨false,.method,key,.empty⟩] => key != "constructor"
  | _ => false

def trial (first : Bool) (seen : List String) (t : Tokens) : Option (Trial × Tokens) := do
  let t ← if first then take [.word "var"] t else pure t
  let t ← finish (← take [.word "called",.eq,.word "false"] t)
  let ((id,expr),t) ← binding t
  guard (!seen.contains id && id != "called")
  let (d,t) ← SmClassMembers.definition t
  let some (.record _) := d.ctor | none
  guard (distractions d.entries)
  let t ← if expr then finish t else pure t
  let (v,t) ← actual (← take [.word "new",.word id,.lp] t)
  let (b,t) ← AsyncFromSync.booleanToken (← take [.word "called",.comma] (← same (← finish t)))
  pure (⟨id,expr,d,v,b⟩,← endCheck t)

def trials : Nat → List String → Tokens → Option (List Trial)
  | 0,_,[] => some []
  | 0,_,_ => none
  | n+1,seen,t => do
    let (q,u) ← trial seen.isEmpty seen t
    pure (q::(← trials n (q.name::seen) u))

def expected (path : List Lexeme) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,u) ← number (← take [.comma] (← take path (← same t)))
  pure (n,← endCheck u)

def create : List Lexeme := [.word "new",.word "base",.lp,.rp]

def returns (e : Entry) : Bool :=
  match e.code with
  | .literal _ => true
  | _ => false

def defaultClass (t : Tokens) : Option Program := do
  let (d,t) ← SmClassMembers.definition (← take [.word "class",.word "base"] t)
  guard (d.ctor.isNone && d.entries.all returns)
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp] (← same t)
  let t ← endCheck (← take [.rp,.comma,.word "base",.dot,.word "prototype"] (← take create t))
  let (a,t) ← expected (create ++ [.dot,.word "method",.lp,.rp]) t
  let (b,t) ← expected (create ++ [.dot,.word "gen",.lp,.rp,.dot,.word "next",.lp,.rp,
    .dot,.word "value"]) t
  let (c,t) ← expected [.word "base",.dot,.word "sMethod",.lp,.rp] t
  let (e,[]) ← expected (create ++ [.dot,.word "answer"]) t | none
  pure (.implicit d ⟨a,b,c,e⟩)

def parse (t : Tokens) : Option Program :=
  defaultClass t <|> (trials 8 [] t).map Program.explicit

end JsProof.Test262.SmClassConstruct
