import Test262ModuleImportSpaceScan

/-!
Parse the complete callback or async function and its invocation.
The accepted trailing then and catch handlers receive normal and
exceptional completions. Parse every assertion and retain assignments as
expressions, separately from Reflect.set.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open ModuleNamespace
namespace Read

open ModuleAsync.Read (take name sameLine)
open ModuleLive.Parse (closeAssertion)
open ModuleThen.Read (specifier report)

-- Only this ordinary forwarding declaration enables the abbreviated call.
def helper (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "hasOwnProperty",.lp,.word "obj",.comma,.word "property",.rp,
    .lc,.word "return"] ts
  guard (sameLine ts)
  take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "obj",.comma,.word "property",.rp,.semi,.rc] ts

def bareVar : Reader Action
  | ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.semi,_⟩ :: more) ← name ts | none
    return (.core (.declaration x (.variable none)),more)
  | _ => none

def front : Reader Action
  | ts => do
    if let some result := bareVar ts <|> Parse.collectionDecl ts then return result
    let (.save true x .symbol,rest) ← Parse.effect ts | none
    return (.save true x .symbol,rest)

def before : Nat → Reader (List Action)
  | 0,_ => none
  | n+1,ts => do
    if let some (a,more) := front ts then
      let (rest,tail) ← before n more
      return (a::rest,tail)
    return ([],ts)

def own (ts : Tokens) : Option (Term × Tokens) :=
  take [.word "hasOwnProperty",.lp] ts >>= Parse.args .own

def moduleTag : Datum := .text ((bytes "Module").map Char.toNat)

-- In this form both operands must refer to the actual namespace
-- parameter. No alias, user getter or initially unbound local is used.
def tagged (param : String) (reflect : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  let t ← if reflect then take [.word "Reflect",.dot,.word "set",.lp,.word param,.comma,
      .word "Symbol",.dot,.word "toStringTag",.comma] ts
    else take [.word param,.lb,.word "Symbol",.dot,.word "toStringTag",.rb,.eq] ts
  let t ← take [.word param,.lb,.word "Symbol",.dot,.word "toStringTag",.rb] t
  let t ← if reflect then take [.rp] t else some t
  return (.apply (.set (!reflect) moduleTag) ⟨param,none⟩ (.constant .tag),t)

def tagThrows (param : String) (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc] ts
  let (expr,t) ← tagged param false t
  return (.throws .typeError expr,← closeAssertion (← take [.semi,.rc] t))

def extra (param : String) (forward : Bool) : Reader Assertion
  | ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (left,⟨.comma,_⟩ :: rest) ← Parse.assignment ts <|>
      tagged param false ts <|> tagged param true ts <|> (if forward then own ts else none) | none
    let (d,tail) ← ModuleLive.Parse.literal rest
    return (.same true left (.literal d),← closeAssertion tail)
  | ⟨.lp,_⟩ :: ts => do
    guard forward
    let (left,tail) ← own ts
    return (.same true left (.literal (.flag true)),← closeAssertion tail)
  | _ => none

def statement (param : String) (forward : Bool) (ts : Tokens) : Option (Action × Tokens) := do
  if let some out := Parse.effect ts <|> bareVar ts <|> Parse.forLoop ts then return out
  let ⟨.word "assert",_⟩ :: rest := ts | none
  let (a,tail) ← extra param forward rest <|> tagThrows param rest
  return (.observe a,tail)

def actions (param : String) (forward : Bool) : Nat → Reader (List Action)
  | _,⟨.rc,_⟩ :: tail => some ([],tail)
  | 0,_ => none
  | fuel+1,ts => do
    let (a,more) ← statement param forward ts
    let (rest,tail) ← actions param forward fuel more
    return (a::rest,tail)

def enter : Reader (Frame × String × String)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: more => do
    let (fn,t) ← name more
    let (x,t) ← name (← take [.lp,.rp,.lc,.word "const"] t)
    let (path,t) ← specifier {} (← take [.eq,.word "await"] t)
    return ((.awaiting fn,x,path),← take [.semi] t)
  | ts => do
    let (path,t) ← specifier {} ts
    let (x,t) ← name (← take [.dot,.word "then",.lp] t)
    guard (sameLine t)
    return ((.handler,x,path),← take [.increment,.lc] t)

def program (ts : Tokens) : Option Program := do
  let forward := helper ts
  let (pre,t) ← before ts.length (forward.getD ts)
  let ((frame,param,path),t) ← enter t
  let (body,t) ← actions param forward.isSome t.length t
  let t ← match frame with
    | .handler => take [.rp] t
    | .awaiting fn => take [.word fn,.lp,.rp] t
  let [] ← report t | none
  return ⟨pre,forward.isSome,frame,param,path,body⟩

end Read

end JsProof.Test262.ModuleImportSpace
