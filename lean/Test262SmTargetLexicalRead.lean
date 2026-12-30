import Test262SmTargetCall
import Test262GeneratorMethodFacts

/-!
Keep every inner source string, whether its result is called, and each placement of the lexical arrow. Both successful and throwing eval sites have dedicated grammars. Recognize only exact loop bodies including their expected operands and both constructor and ordinary call forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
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

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

abbrev scheme := SmTargetCall.scheme
abbrev piece := SmTargetCall.piece
abbrev lex := SmTargetCall.lex

inductive Plan where
  | escape (functionBody outside : Text)
  | evaluate (outside throughArrow indirect : Text)
  | pause
  deriving Lean.ToExpr

inductive Probe where
  | local | immediate | direct (code : Text) | throughArrow (code : Text) | callResult (code : Text)
  deriving Lean.ToExpr

structure Program where
  plan : Plan
  name : String
  formal : String
  checks : List Probe
  count : Nat
  deriving Lean.ToExpr

def evalCall (name : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word name,.lp] t)
  pure (s,← take [.rp] t)

def globalArrow (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← evalCall "eval" (← SmClassEnvironments.throws "SyntaxError" t)
  pure (s,← finish (← take [.rp] t))

def attempt (aliasName : Option String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "try",.lc] t
  let (s,t) ← match aliasName with
    | none => evalCall "eval" t
    | some x => do
      let t ← tight (← take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t)
      let (s,t) ← evalCall x t
      pure (s,← take [.rc,.rp,.lp,.rp] (← finish t))
  let t ← take [.word "false",.comma,.word "true",.rp] (← same (← finish t))
  let (name,t) ← cls (← take [.rc,.word "catch",.lp] (← finish t))
  let t ← take [.rp,.lc,.word "if",.lp,.bang,.lp,.word name,.word "instanceof",
    .word "SyntaxError",.rp,.rp,.word "throw"] t
  pure (s,← take [.rc] (← finish (← take [.word name] (← tight t))))

def opening (t : Tokens) : Option (Plan × Option String × Tokens) := do
  if let some u := take [.word "new",.word "Function",.lp] t then
    let (compiled,u) ← textToken u
    let (outside,u) ← globalArrow (← finish (← take [.rp] u))
    pure (.escape compiled outside,none,u)
  else if (take [.word "try"] t).isSome then
    let (outer,u) ← attempt none t
    let (second,u) ← globalArrow u
    let (aliasName,u) ← cls (← take [.word "let"] u)
    let (indirect,u) ← attempt (some aliasName) (← finish (← take [.eq,.word "eval"] u))
    pure (.evaluate outer second indirect,some aliasName,u)
  else pure (.pause,none,t)

def arrow (t : Tokens) : Option Tokens := do
  take [.arrow] (← tight (← take [.lp,.rp] t))

def currentProbe (t : Tokens) : Option (Probe × Tokens) := do
  if let some u := target t then pure (.local,u)
  else if let some u := take [.lp] t then
    let u ← arrow u
    let (a,u) ← if let some v := target u then pure (Probe.immediate,v) else do
      let (s,v) ← evalCall "eval" u
      pure (Probe.throughArrow s,v)
    pure (a,← take [.rp,.lp,.rp] u)
  else
    let (s,u) ← evalCall "eval" t
    if let some v := take [.lp,.rp] u then pure (.callResult s,v)
    else pure (.direct s,u)

def probes (formal : String) : Nat → Tokens → Option (List Probe × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some u := same t then
      let (a,u) ← currentProbe u
      let (ps,u) ← probes formal n (← finish (← take [.comma,.word formal,.rp] u))
      pure (a::ps,u)
    else pure ([],t)

def escaped (word : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lp] (← tight (← take [.word word] t))
  finish (← take [.rp] (← target (← arrow t)))

def callable (p : Plan) (t : Tokens) : Option (String × String × List Probe × Tokens) := do
  let t ← take [.word "function"] t
  let t ← match p with | .pause => take [.star] t | _ => some t
  let (name,t) ← cls t
  let (x,t) ← cls (← take [.lp] t)
  let (ps,t) ← probes x 10 (← take [.rp,.lc] t)
  guard (!ps.isEmpty)
  let t ← match p with
    | .escape .. => escaped "return" t
    | .evaluate .. => some t
    | .pause => escaped "yield" t
  pure (name,x,ps,← take [.rc] t)

def repeatBody (p : Plan) (name : String) (construct : Bool) (t : Tokens) : Option Tokens := do
  let t ← match p with | .evaluate .. => some t | _ => same t
  let t ← if construct then take [.word "new"] t else some t
  let v := if construct then name else "undefined"
  let t ← take [.word name,.lp,.word v,.rp] t
  let t ← match p with
    | .escape .. => take [.lp,.rp,.comma,.word v,.rp] t
    | .evaluate .. => some t
    | .pause => take [.dot,.word "next",.lp,.rp,.dot,.word "value",.lp,.rp,.comma,.word v,.rp] t
  finish t

def parse (t : Tokens) : Option Program := do
  let (p,aliasName,t) ← opening t
  let (name,x,probes,t) ← callable p t
  let (k,n,t) ← counter t
  guard (name != k && aliasName != some k && aliasName != some name)
  let header := loopHead (some (k,n)) [name]
  let (_,t) ← header t
  let t ← repeatBody p name false t
  let t ← match p with
    | .pause => some t
    | _ => do
      let (_,u) ← header t
      repeatBody p name true u
  let [] := t | none
  pure ⟨p,name,x,probes,n⟩

end JsProof.Test262.SmTargetLexical
