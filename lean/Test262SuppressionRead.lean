import Test262SuppressionRows

/-! Parse the constructor arguments, object methods and descriptor observations independently. A line break in a restricted return, throw or arrow production prevents the proposed reading. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

abbrev Tokens := ResourceStack.Tokens
abbrev lexAll := ResourceStack.lexAll

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
open ProxyCall.Read (assertionEnd)
open ResourceInspect (Fields)
open ResourceInspect.Parse (same)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def strLit : Reader Values.Text
  | ⟨.str v,_⟩::t => some (v,t)
  | _ => none

def bool : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def simple : Reader Message
  | ⟨.number n,_⟩::t => do guard (n < 1000000); return (.literal (num n),t)
  | ⟨.str v,_⟩::t => some (.literal (.primitive (.text v)),t)
  | ⟨.word "true",_⟩::t => some (.literal (flag true),t)
  | ⟨.word "false",_⟩::t => some (.literal (flag false),t)
  | ⟨.word "undefined",_⟩::t => some (.literal .undef,t)
  | ⟨.word "null",_⟩::t => some (.literal (.primitive .null),t)
  | ⟨.word "Symbol",_⟩::t => do return (.symbol,← take [.lp,.rp] t)
  | _ => none

def method (ts : Tokens) : Option (Behavior × Tokens) := do
  if let some t := take [.colon,.word "undefined"] ts then return (.absent,t)
  let t ← take [.lp,.rp,.lc] ts
  let ⟨.word keyword,_⟩::a::rest := t | none
  guard (!a.line)
  let t := a::rest
  if keyword = "return" then
    if let some t := take [.word "Symbol",.lp,.rp,.semi,.rc] t then return (.symbol,t)
    let (s,t) ← strLit t
    return (.answer s,← take [.semi,.rc] t)
  guard (keyword = "throw")
  if let some t := take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t then
    return (.failure,t)
  let (s,t) ← strLit t
  return (.poison s,← take [.semi,.rc] t)

/-- With no own @@toPrimitive, accept only a toString returning text.
With an explicit Symbol.toPrimitive field, both ordinary candidates
must be spelled out. No missing built-in fallback is guessed. -/
def record (ts : Tokens) : Option (Message × Tokens) := do
  let t ← take [.lc] ts
  if let some t := take [.word "toString"] t then
    let (.answer s,t) ← method t | none
    return (.record [(.string,.answer s)],← take [.rc] t)
  let t ← take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
  let (a,t) ← method t
  let (b,t) ← method (← take [.comma,.word "toString"] t)
  let (c,t) ← method (← take [.comma,.word "valueOf"] t)
  return (.record [(.primitive,a),(.string,b),(.value,c)],← take [.rc] t)

def message (ts : Tokens) := simple ts <|> record ts

def field (f : Fields) (ts : Tokens) : Option (Fields × Tokens) := do
  let (k,t) ← word ts
  let t ← take [.colon] t
  if k = "value" then
    guard f.value.isNone
    if let some t := take [.word "SuppressedError"] t then
      return ({f with value := some .constructor},t)
    let (s,t) ← strLit t
    return ({f with value := some (.literal (.primitive (.text s)))},t)
  let (v,t) ← bool t
  match k with
  | "enumerable" => guard f.enumerable.isNone; return ({f with enumerable := some v},t)
  | "configurable" => guard f.configurable.isNone; return ({f with configurable := some v},t)
  | "writable" => guard f.writable.isNone; return ({f with writable := some v},t)
  | _ => none

def fields : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | fuel+1,f,ts => do
    let (f,t) ← field f ts
    if let some t := take [.rc,.rp,.semi] t then return (f,t)
    let t ← take [.comma] t
    if let some t := take [.rc,.rp,.semi] t then return (f,t)
    fields fuel f t

def descriptor (target : List Lexeme) (name : String) (ts : Tokens) : Option (Fields × Tokens) := do
  let t ← take ([.word "verifyProperty",.lp] ++ target ++ [.comma,.str (ascii name),.comma,.lc]) ts
  fields 4 {} t

def ctor : List Lexeme := [.word "SuppressedError"]
def proto := ctor ++ [.dot,.word "prototype"]
def initHead : List Lexeme := [.word "new"] ++ ctor ++ [.lp]
def third : List Lexeme := [.word "undefined",.comma,.word "undefined",.comma]

def success (n : String) (ts : Tokens) : Option (Action × Tokens) := do
  let (msg,t) ← message (← take (initHead ++ third) ts)
  let (f,t) ← descriptor [.word n] "message" (← take [.rp,.semi] t)
  return (.inspect msg f,t)

def failure (n : String) (ts : Tokens) : Option (Action × Tokens) := do
  let (msg,t) ← message ts
  let (e,t) ← word (← take [.semi,.word "assert",.dot,.word "throws",.lp] t)
  let ex ← match e with
    | "TypeError" => some Fault.typeError
    | "Test262Error" => some Fault.testError
    | _ => none
  let ⟨.arrow,false⟩::t ← take [.comma,.lp,.rp] t | none
  let t ← take ([.lc] ++ initHead ++ third ++ [.word n,.rp,.semi,.rc]) t
  return (.abrupt msg ex,← assertionEnd t)

def omitted (n : String) (ts : Tokens) : Option (Action × Tokens) := do
  let t ← take initHead ts
  let explicit := take (third ++ [.word "undefined"]) t
  let t ← if let some t := explicit then some t else take [.lb,.rb] t
  let (b,t) ← bool (← take ([.rp,.semi] ++ same ++ [.word "Object",.dot,.word "prototype",.dot,
    .word "hasOwnProperty",.dot,.word "call",.lp,.word n,.comma,.str (ascii "message"),.rp,.comma]) t)
  return (.missing explicit.isSome b,← assertionEnd t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (n,t) ← word (← take [.word "var"] ts)
  guard (Realm.available n && !["assert","verifyProperty","undefined","eval","arguments"].contains n)
  let t ← take [.eq] t
  let (a,t) ← success n t <|> failure n t <|> omitted n t
  return (⟨n,a⟩,t)

def rows : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | fuel+1,ts => do
    let (r,t) ← row ts
    if t.isEmpty then return [r]
    return r::(← rows fuel t)
end Parse

end JsProof.Test262.Suppression
