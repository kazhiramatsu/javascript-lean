import Test262CallerPolicyOwners

/-!
Complete outer syntax. The guard and both repeated reads share one reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

def access (ts : Tokens) : Option Program := do
  let lit := take [.word "var",.word "o",.eq,.lc] ts
  let defined := take (box ++ [.word "Object",.dot,.word "defineProperty",.lp,
    .word "o",.comma,.str (ascii "foo"),.comma,.lc]) ts
  let ts ← if defined.isSome then defined else lit
  let ⟨.word k,_⟩::ts := ts | none
  guard (k = "get" ∨ k = "set")
  let literal := defined.isNone
  let ts ← if literal then take [.word "foo"] ts else take [.colon,.word "function"] ts
  let args := if k = "set" then [Lexeme.word "stuff"] else []
  let ts ← take ([.lp] ++ args ++ [.rp,.lc] ++ strictG ++ [.rc,.rc]) ts
  let ts ← if literal then finish ts else take [.rp,.semi] ts
  let ts ← take (beginThrow ++ [.word "o",.dot,.word "foo"]) ts
  let (v,ts) ← if k = "set" then do
    let (v,ts) ← numberToken (← take [.eq] ts)
    guard (v < 1000)
    pure (some v,ts)
  else pure (none,ts)
  finalG false (← take ([.semi] ++ endThrow) ts)
  pure ⟨.accessor literal v,none⟩

def operation : Reader Way
  | ⟨.word "apply",_⟩::ts => some (.apply,ts)
  | ⟨.word "call",_⟩::ts => some (.call,ts)
  | ⟨.word "bind",_⟩::ts => some (.bind,ts)
  | _ => none

def argument : Reader Arg
  | ⟨.word "null",_⟩::ts => some (.nil,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "o",_⟩::ts => some (.object,ts)
  | ⟨.word "global",_⟩::ts => some (.global,ts)
  | ⟨.word "this",_⟩::ts => some (.top,ts)
  | ts => some (.omitted,ts)

def Via.returned : Via → Bool
  | .eval | .function true => true
  | _ => false

def Via.needsGlobal : Via → Bool
  | .dispatch _ .global | .dispatch _ .top => true
  | _ => false

def Via.needsBox : Via → Bool
  | .dispatch _ .object => true
  | _ => false

def callBridge (ts : Tokens) : Option (Via × Option Text × Tokens) := do
  if let some ts := take [.word "f",.dot] ts then
    let (op,ts) ← operation ts
    let (recv,ts) ← argument (← take [.lp] ts)
    let args := if op = .bind then [Lexeme.lp,.rp] else []
    let ts ← take ([.rp] ++ args ++ [.semi]) ts
    pure (.dispatch op recv,none,ts)
  else if let some ts := take [.word "eval",.lp] ts then
    let (s,ts) ← textToken ts
    pure (.eval,some s,← take [.rp,.semi] ts)
  else
    let (c,s,ts) ← dynamicCall ts
    pure (.function c,some s,← take [.lp,.rp,.semi] ts)

def forwarding (legacy : Bool) (ts : Tokens) : Option (Via × Option Text × Tokens) := do
  if let some ts := take [.word "function",.word "foo",.lp,.rp,.lc] ts then
    let ts ← if legacy then take strictStart ts else ret true ts
    let ts ← take (call "f" ++ [.rc]) ts
    let enclosed := if legacy then call "foo" else beginThrow ++ call "foo" ++ endThrow
    pure (.named,none,← take enclosed ts)
  else
    let start := if legacy then [.lp] ++ closure ++ strictStart else beginThrow
    let ts ← take start ts
    let returns := if legacy then take [.word "return"] ts else none
    let ts ← if returns.isSome then tight (returns.getD ts) else pure ts
    let (v,s,ts) ← callBridge ts
    guard (returns.isSome = (legacy && v.returned))
    let ending := if legacy then [.rc,.rp,.lp,.rp,.semi] else endThrow
    pure (v,s,← take ending ts)

def routed (ts : Tokens) : Option Program := do
  let g := take [.word "var",.word "global",.eq,.word "this",.semi] ts
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc] (g.getD ts)
  let strict := take strictStart ts
  let legacy := strict.isNone
  let ts ← ret legacy (strict.getD ts)
  let ts ← take (call "gNonStrict" ++ [.rc,.semi]) ts
  let o := take box ts
  let (v,s,ts) ← forwarding legacy (o.getD ts)
  guard (g.isSome = v.needsGlobal ∧ o.isSome = v.needsBox)
  finalG legacy ts
  pure (through legacy v s)

def alternateG (ts : Tokens) : Option (Helper × Option Text × Tokens) := do
  if let some ts := take [.word "var",.word "gNonStrict",.eq] ts then
    if let some ts := take closure ts then
      let ts ← take (guardBody "gNonStrict" ++ [.rc]) (← ret true ts)
      pure (.variable,none,← finish ts)
    else if let some ts := take [.word "gNonStrictBindee",.dot,.word "bind",.lp,.word "null",.rp,.semi] ts then
      pure (.bound,none,ts)
    else
      let (false,s,ts) ← dynamicCall ts | none
      pure (.dynamic,some s,← take [.semi] ts)
  else
    let ts ← take [.word "var",.word "o",.eq,.lc,.word "get",.word "gNonStrict",
      .lp,.rp,.lc,.word "var",.word "tmp",.eq,.word "Object",.dot,
      .word "getOwnPropertyDescriptor",.lp,.word "o",.comma,.str (ascii "gNonStrict"),
      .rp,.dot,.word "get",.semi] ts
    let ts ← take (guardBody "tmp" ++ [.rc,.rc,.semi]) (← ret true ts)
    pure (.getter,none,ts)

def alternate (ts : Tokens) : Option Program := do
  let (helper,s,ts) ← alternateG ts
  let ts ← take ([.word "function",.word "f",.lp,.rp,.lc] ++ strictStart) ts
  let ts ← if helper = .getter then do
    take [.word "o",.dot,.word "gNonStrict",.semi] (← ret true ts)
  else take (call "gNonStrict") ts
  let ts ← take ([.rc] ++ beginThrow ++ call "f" ++ endThrow) ts
  if helper = .bound then finalG false ts "gNonStrictBindee" else guard ts.isEmpty
  pure ⟨.alternate helper,s⟩

def parse (ts : Tokens) : Option Program :=
  inactive ts <|> oneOwner ts <|> twoOwners ts <|> access ts <|> routed ts <|>
  constructed ts <|> evaluated ts <|> alternate ts

end JsProof.Test262.CallerPolicy
