import Test262ClassCaptureArgsMember

/-!
Consume declarations, nested bodies, calls and the complete ordered assertion sequence. Only the nested function and method bodies may reference arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassCaptureArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

abbrev lex := AsyncFromSync.lexAll

structure Program where
  methods : Bool
  calls : List Invocation
  deriving Repr, Lean.ToExpr

def localName : Bool → Role → String
  | _,.getter => "getter"
  | _,.setter => "setter"
  | false,.regular => "fn"
  | false,.generator => "gen"
  | false,.asynchronous => "asyncFn"
  | true,.regular => "method"
  | true,.generator => "genMethod"
  | true,.asynchronous => "asyncMethod"

def globalNames (methods : Bool) (r : Role) : List Lexeme :=
  let base := localName methods r
  let param := if r = .getter then [] else [Lexeme.comma,.word (base ++ "Param")]
  [.word "var",.word base] ++ param ++ [.semi]

def parameters (methods : Bool) (r : Role) : List Lexeme :=
  let base := localName methods r
  let pattern := if r = .getter then [] else
    [Lexeme.lc,.word "test262",.eq,.word (base ++ "Param"),.eq,.word "arguments",.rc]
  [.lp] ++ pattern ++ [.rp,.lc,.word base,.eq,.word "arguments",.semi,.rc]

def signature (methods : Bool) (r : Role) (ts : Tokens) : Option Tokens := do
  let ts ← if methods then some ts else take [.lp] ts
  let ts ← if r = .asynchronous then do tight (← take [.word "async"] ts)
    else some ts
  let head := if !methods then
      if r = .generator then [Lexeme.word "function",.star] else [.word "function"]
    else match r with
      | .generator => [.star,.word "gen"]
      | .getter => [.word "get",.word "accessor"]
      | .setter => [.word "set",.word "accessor"]
      | other => [.word (Methods.name other)]
  let suffixForm := if methods then [] else [Lexeme.rp]
  take (head ++ parameters methods r ++ suffixForm) ts

def actual (methods : Bool) (r : Role) (ts : Tokens) : Option (Option Text × Tokens) := do
  let ts ← if methods then take [.word "instance",.dot,.word (Methods.name r)] ts
    else signature false r ts
  match r with
  | .getter => pure (none,← take [.semi] ts)
  | .setter =>
    let (s,ts) ← textToken (← take [.eq] ts)
    pure (some s,← take [.semi] ts)
  | other =>
    let resume := if other = .generator then [Lexeme.dot,.word "next",.lp,.rp] else []
    let (s,ts) ← textToken (← take [.lp] ts)
    pure (some s,← take ([.rp] ++ resume ++ [.semi]) ts)

abbrev Supplied := Role × Option Text

def invocations (methods : Bool) : List Role → Tokens → Option (List Supplied × Tokens)
  | [],ts => some ([],ts)
  | r::rs,ts => do
    let (v,ts) ← actual methods r ts
    let (more,ts) ← invocations methods rs ts
    pure ((r,v)::more,ts)

def members : List Role → Tokens → Option Tokens
  | [],ts => some ts
  | r::rs,ts => do members rs (← signature true r ts)

def comparisonRead (name loc : String) (ts : Tokens) : Option (Option Text × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "compareArray",.lp,.lb] ts
  let v := textToken ts
  let after := if let some (_,after) := v then after else ts
  let ts ← take [.rb,.comma,.word name,.comma,.str (ascii loc),.rp,.semi] after
  pure (v.map Prod.fst,ts)

def assertions (methods : Bool) : List Supplied → Tokens → Option (List Invocation)
  | [],ts => if ts.isEmpty then some [] else none
  | (r,v)::rest,ts => do
    let name := localName methods r
    let (body,ts) ← comparisonRead name "body" ts
    let (formal,ts) ← if r = .getter then some (none,ts)
      else comparisonRead (name ++ "Param") "parameter" ts
    pure (⟨r,v,body,formal⟩ :: (← assertions methods rest ts))

def parse (ts : Tokens) : Option Program := do
  let extra := take [.word "var",.word "instance",.semi] ts
  let methods := extra.isSome
  let roles := required methods
  let ts ← take (roles.flatMap (globalNames methods) ++
    [.word "class",.word "C",.lc,.word "static",.lc]) (extra.getD ts)
  let (calls,ts) ← if methods then do
    let ts ← take [.word "instance",.eq,.word "new",.word "class",.lc] ts
    let ts ← members roles ts
    invocations true roles (← take [.rc,.lp,.rp,.semi,.rc,.rc] ts)
  else do
    let (calls,ts) ← invocations false roles ts
    pure (calls,← take [.rc,.rc] ts)
  pure ⟨methods,← assertions methods calls ts⟩

end JsProof.Test262.ClassCaptureArgs
