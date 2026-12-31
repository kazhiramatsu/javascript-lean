import Test262SmClassLabelsSyntax

/-!
Keep the checked class name independent of the immediately preceding declaration. Named expressions bind exactly the declared inner name. Only property assignments may omit it. Consume the optional callable argument and all Boolean checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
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
open SmClassMembers (Closure)


def label : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::t => do
    guard (Classes.Derived.upper x)
    pure (x,t)
  | _ => none

def readMember (t : Tokens) : Option (Member × Tokens) := do
  if let some u := take [.word "name",.lp,.rp,.lc,.rc] t then return (.method,u)
  if let some u := take [.word "set",.word "name",.lp,.word "v",.rp,.lc,.rc] t then return (.setter,u)
  let t ← take [.word "get"] t
  let (via,u) ← if let some u := take [.word "name"] t then pure (false,u)
    else do pure (true,← take [.lb,.word "prop",.lp,.rp,.rb] t)
  let (value,u) ← textToken (← tight (← take [.lp,.rp,.lc,.word "return"] u))
  pure (.getter via value,← take [.rc] (← finish u))

def fields : Nat → Tokens → Option (List Member × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.rc] t then return ([],u)
    let (m,u) ← readMember (← take [.word "static"] t)
    let (ms,u) ← fields n u
    pure (m::ms,u)

def namedClass (form : Shape) (name : String) (t : Tokens) : Option (Command × Tokens) := do
  let (base,u) ← if let some u := take [.word "extends"] t then do
    let (parent,u) ← label u
    pure (some parent,u)
  else pure (none,t)
  let t ← take [.lc] u
  let (ctor,t) ← if let some u := take [.word "constructor",.lp,.rp,.lc,.rc] t then
    pure (true,u) else pure (false,t)
  let (ms,t) ← fields 5 t
  let t ← if form = .declaration then pure t else finish t
  pure (.declare ⟨form,name,base,ctor,ms⟩,t)

def assign (t : Tokens) : Option (Command × Tokens) := do
  if let some u := take [.word "tmp",.eq,.lc,.rc] t then return (.temp,← finish u)
  let (id,u) ← label t
  let u ← take [.eq] u
  if let some v := take [.word "class",.word id] u then return ← namedClass .expression id v
  namedClass .assignment id (← take [.word "tmp",.dot,.word "value",.eq,.word "class"] u)

def booleanArg (t : Tokens) := do AsyncFromSync.booleanToken (← take [.comma] t)

def check (t : Tokens) : Option (Command × Tokens) := do
  let (id,t) ← label t
  let t ← take [.comma] t
  let (name,t) ← if let some u := take [.word "undefined"] t then pure (none,u)
    else do
      let (x,u) ← textToken t
      pure (some x,u)
  let (v,t) ← booleanArg t
  let (g,t) ← booleanArg t
  let (s,t) ← booleanArg t
  let (f,t) ← if let some a := booleanArg t then pure a else pure (false,t)
  guard (!v || (!g && !s))
  guard (!f || v)
  pure (.check ⟨id,name,v,g,s,f⟩,← endCheck t)

def statement (t : Tokens) : Option (Command × Tokens) := do
  if let some u := take [.word "testName",.lp] t then return ← check u
  if let some u := take [.word "delete"] t then
    let (id,v) ← label u
    return (.remove id,← finish (← take [.dot,.word "name"] v))
  if let some u := take [.word "class"] t then
    let (name,v) ← label u
    return ← namedClass .declaration name v
  if let some u := take [.word "let"] t then return ← assign u
  let t ← tight (← take [.word "function",.word "prop",.lp,.rp,.lc,.word "return"] t)
  pure (.helper,← take [.str (ascii "name"),.semi,.rc] t)

def commands : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (c,u) ← statement t
    pure (c::(← commands n u))

def parse (t : Tokens) : Option Program := do
  let ts ← take content t
  let qs ← commands 96 ts
  let some (.check _) := qs.getLast? | none
  pure qs

end JsProof.Test262.SmClassLabels
