import Test262SmClassLoopRepeat
import Test262SmSuperSpreadArray
import Test262SmSuperSpreadRead
import Test262SmClassEnvironmentsLex
import ObjectBoundMetadataRules
import ObjectBoundConstruct

/-!
Direct and bound invocations share the loop grammar. Retain numeric limits, each actual argument, spread, construction, the function body and every asserted operand. Exclude loop variables that intercept any callee, argument or constant used in the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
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

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.','.'::'.'::more => some (.symbol SmSuperSpread.dots,more)
  | '<','!'::_ | '<','<'::_ | '<','='::_ => none
  | '<',_ => some (.symbol SmStrictRebind.less,cs)
  | _,_ => SmClassEnvironments.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

inductive Mode where
  | direct (body : Text)
  | bound
  deriving Lean.ToExpr

def Mode.dynamic : Mode → Bool | .direct .. => true | _ => false
def Mode.arity : Mode → Nat | .direct .. => 2 | _ => 1

inductive Arg where | target | wrapper | undef | null | nat (n : Nat)
  deriving Lean.ToExpr

structure Row where
  iterations : Nat
  construct : Bool
  expanded : Bool
  inputs : List Arg
  deriving Lean.ToExpr

structure Program where
  name : String
  mode : Mode
  rows : List Row
  deriving Lean.ToExpr

def target := take [.word "new",.dot,.word "target"]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

-- Observe new.target against the first formal parameter. A second
-- formal in the direct-call probe is intentionally unused.
def functionHead (direct : Bool) (t : Tokens) : Option (String × Tokens) := do
  let (name,t) ← cls (← take [.word "function"] t)
  let (formal,t) ← cls (← take [.lp] t)
  let t ← if direct then do
      let (unused,u) ← cls (← take [.comma] t)
      guard (unused != formal)
      pure u
    else some t
  let t ← target (← same (← take [.rp,.lc] t))
  let t ← finish (← take [.comma,.word formal,.rp] t)
  pure (name,← take [.rc] t)

def counter (t : Tokens) : Option (String × Nat × Tokens) := do
  let (n,t) ← cls (← take [.word "const"] t)
  let (count,t) ← number (← take [.eq] t)
  pure (n,count,← finish t)

def loopHead (source : Option (String × Nat)) (forbidden : List String) (t : Tokens) :
    Option (Nat × Tokens) := do
  let (i,t) ← cls (← take [.word "for",.lp,.word "let"] t)
  guard (!forbidden.contains i)
  let t ← take [.eq,.number 0,.semi,.word i,SmStrictRebind.less] t
  let (n,t) ← match source with
    | none => number t
    | some (x,n) => do
      guard (i != x)
      pure (n,← take [.word x] t)
  guard (0 < n)
  pure (n,← take [.increment,.rp] (← tight (← take [.semi,.word i] t)))

def argument (name callee : String) : Tokens → Option (Arg × Tokens)
  | ⟨.word "undefined",_⟩::rest => some (.undef,rest)
  | ⟨.word "null",_⟩::rest => some (.null,rest)
  | ⟨.word x,_⟩::rest => do
    if x = name then pure (.target,rest)
    else do guard (x == callee);pure (.wrapper,rest)
  | t => do let (n,t) ← number t;pure (.nat n,t)

def arguments (name callee : String) : Nat → Tokens → Option (List Arg × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← argument name callee t
    if let some u := take [.comma] t then
      let (vs,u) ← arguments name callee n u
      pure (v::vs,u)
    else pure ([v],t)

def row (name callee : String) (bound : Option (String × Nat)) (t : Tokens) :
    Option (Row × Tokens) := do
  let (n,t) ← loopHead bound [name,callee] t
  let construct := take [.word "new"] t
  let t ← take [.word callee,.lp] (construct.getD t)
  let expanded := take [SmSuperSpread.dots,.lb] t
  let (args,t) ← arguments name callee 8 (expanded.getD t)
  let t ← if expanded.isSome then take [.rb] t else some t
  pure (⟨n,construct.isSome,expanded.isSome,args⟩,← finish (← take [.rp] t))

def rows (name callee : String) (bound : Option (String × Nat)) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,t => do
    let (r,t) ← row name callee bound t
    pure (r::(← rows name callee bound fuel t))

def parse (t : Tokens) : Option Program := do
  let (name,kind,callee,limitName,t) ← if let some u := take [.word "var"] t then do
      let (unused,u) ← cls u
      let (text,u) ← textToken (← take [.eq,.word "new",.word "Function",.lp] u)
      let (name,u) ← functionHead true (← finish (← take [.rp] u))
      guard (unused != name)
      pure (name,Mode.direct text,name,none,u)
    else do
      let (name,u) ← functionHead false t
      let (aliasName,u) ← cls (← take [.word "let"] u)
      guard (aliasName != name)
      let u ← finish (← take [.eq,.word name,.dot,.word "bind",.lp,.word "undefined",.rp] u)
      let (x,n,u) ← counter u
      guard (x != name && x != aliasName)
      pure (name,Mode.bound,aliasName,some (x,n),u)
  let (r,t) ← row name callee limitName t
  pure ⟨name,kind,r::(← rows name callee limitName 20 t)⟩

end JsProof.Test262.SmTargetCall
