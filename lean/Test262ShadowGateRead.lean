import Test262ShadowGateProgram

/-!
Parse the complete assertion body and the exact conversion callbacks.
Arrow heads, throw and return impose a no-line-terminator boundary.
Non-executed argument strings are retained or projected to their tags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
abbrev lex := ShadowBase.lex

def setupRealm : List Lexeme :=
  [.word "const",.word "r",.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi]

def throwsHead (failure : String) : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word failure,.comma]

def arrow (failure : String) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take (throwsHead failure ++ [.lp,.rp]) ts | none
  return t

def init (m : Method) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← GlobalPrimitive.start [.word "typeof",.word "ShadowRealm",.dot,.word "prototype",
    .dot,.word m.name] ts
  let (s,t) ← string t
  return (s,← message t)

def bogus (m : Method) (ts : Tokens) : Option Scenario := do
  let t ← take ([.word "const",.word "bogus",.eq,.lc,.rc,.semi] ++ throwsHead "TypeError" ++
    [.word "function",.lp,.rp,.lc,.word "r",.dot,.word m.name,.dot,.word "call",.lp,
      .word "bogus",.comma]) ts
  let (first,t) ← string t
  let (other,t) ← match m with
    | .evaluate => pure (Objects.Value.undef,t)
    | .importValue => do
      let (other,t) ← string (← take [.comma] t)
      pure (Objects.Value.primitive (.text other),t)
  let [] ← message (← take [.rp,.semi,.rc] t) | none
  return .bogus m first other

def badCall (ts : Tokens) : Option Tokens := do
  take [.word "r",.dot,.word "evaluate",.lp] (← arrow "TypeError" ts)

def simple (arg : Lexeme) (ts : Tokens) : Option Tokens := do
  take [arg,.rp,.rp,.semi] (← badCall ts)

def nonString (ts : Tokens) : Option Scenario := do
  let (_,t) ← string (← take [.lb] (← badCall ts))
  let t ← take [.rb,.rp,.rp,.semi] t
  let ⟨.str _,false⟩::t ← take [.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.rp,
    .lc,.word "return"] (← badCall t) | none
  let t ← take [.semi,.rc,.rc,.rp,.rp,.semi] t
  let t ← simple (.number 1) t
  let t ← simple (.word "null") t
  let t ← simple (.word "undefined") t
  let t ← simple (.word "true") t
  let t ← simple (.word "false") t
  let (_,t) ← string (← take [.word "new",.word "String",.lp] (← badCall t))
  let [] ← take [.rp,.rp,.rp,.semi] t | none
  return .nonString

def testThrow (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.word "count",.addEq,.number 1,.semi,.word "throw"] ts | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc] t

def badName (ts : Tokens) : Option Scenario := do
  let t ← take [.word "const",.word "exportName",.eq,.lc,.word "toString",.lp,.rp,.lc] ts
  let t ← take [.rc,.semi] (← testThrow t)
  let t ← take [.lc,.word "r",.dot,.word "importValue",.lp,.str [],.comma,.word "exportName",.rp,
    .semi,.rc,.rp,.semi] (← arrow "TypeError" t)
  let (n,t) ← numberLit (← GlobalPrimitive.start [.word "count"] t)
  let [] ← take [.rp,.semi] t | none
  return .badKey n

def assign (k : KeyKind) (normal : Bool) (ts : Tokens) : Option Tokens := do
  let path : List Lexeme := match k with
    | .value => [.dot,.word "valueOf"]
    | .string => [.dot,.word "toString"]
    | .exotic => [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]
  let t ← take ([.word "specifier"] ++ path ++ [.eq,.word "function",.lp,.rp,.lc]) ts
  if normal then take [.semi] (← testThrow t)
  else
    let ⟨.word "new",false⟩::t ← take [.word "count",.addEq,.number 1000,.semi,.word "throw"] t | none
    let (_,t) ← string (← take [.word "Error",.lp] t)
    take [.rp,.semi,.rc,.semi] t

def abrupt (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.lc,.word "r",.dot,.word "importValue",.lp,.word "specifier",.rp,.semi,.rc]
    (← arrow "Test262Error" ts)
  let (n,t) ← numberLit (← GlobalPrimitive.start [.word "count"] (← message t))
  return (n,← message t)

def clear := take [.word "count",.eq,.number 0,.semi]

def phasesRead (ts : Tokens) : Option Scenario := do
  let t ← take [.word "const",.word "specifier",.eq,.word "Object",.dot,.word "create",
    .lp,.word "null",.rp,.semi] ts
  let (a,t) ← abrupt (← assign .value true t)
  let t ← assign .value false (← clear t)
  let (b,t) ← abrupt (← assign .string true t)
  let t ← assign .exotic true (← clear t)
  let (c,[]) ← abrupt (← assign .string false t) | none
  return .specifier a b c

def counted (ts : Tokens) : Option Scenario := do
  let t ← take [.word "let",.word "count",.eq,.number 0,.semi] ts
  badName t <|> phasesRead t

def header (m : Method) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← GlobalPrimitive.start [.word "isConstructor",.lp,.word "ShadowRealm",.dot,.word "prototype",
    .dot,.word m.name,.rp] ts
  let (x,t) ← boolean t
  return (x,← message t)

def force (m : Method) (direct : Bool) (ts : Tokens) : Option Tokens := do
  let path : List Lexeme :=
    if direct then [.word "ShadowRealm",.dot,.word "prototype"] else [.word "r"]
  take ([.lc,.word "new"] ++ path ++ [.dot,.word m.name,.lp]) (← arrow "TypeError" ts)

def constructorEvaluation (want : Bool) (ts : Tokens) : Option Scenario := do
  let t ← take ([.str [],.rp,.semi,.rc,.rp,.semi] ++ setupRealm ++
    [.word "r",.dot,.word "evaluate",.lp,.str (ascii "globalThis.x = 0"),.rp,.semi])
    (← force .evaluate true ts)
  let t ← message (← take [.str (ascii "globalThis.x += 1;"),.rp,.semi,.rc]
    (← force .evaluate false t))
  let (n,t) ← numberLit (← GlobalPrimitive.start [.word "r",.dot,.word "evaluate",
    .lp,.str (ascii "globalThis.x"),.rp] t)
  let [] ← message t | none
  return .newEval want n

def importArgs (direct : Bool) (ts : Tokens) : Option (Text × Text × Tokens) := do
  let (s,t) ← string (← force .importValue direct ts)
  let (k,t) ← string (← take [.comma] t)
  return (s,k,← message (← take [.rp,.semi,.rc] t))

def constructorCase (m : Method) (ts : Tokens) : Option Scenario := do
  let (want,t) ← header m ts
  match m with
  | .evaluate => constructorEvaluation want t
  | .importValue =>
    let (s,k,t) ← importArgs true t
    let (u,v,[]) ← importArgs false (← take setupRealm t) | none
    return .newImport want s k u v

def regular (m : Method) (ts : Tokens) : Option Scenario := do
  let t ← take setupRealm ts
  bogus m t <|> match m with
    | .evaluate => nonString t
    | .importValue => counted t

def read (m : Method) (ts : Tokens) : Option Program := do
  let (kind,t) ← init m ts
  let behavior ← regular m t <|> constructorCase m t
  guard (behavior.method = m)
  return ⟨kind,behavior⟩

def parse (ts : Tokens) : Option Program := read .evaluate ts <|> read .importValue ts

end JsProof.Test262.ShadowGate
