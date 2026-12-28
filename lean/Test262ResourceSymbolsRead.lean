import Test262ResourceSymbolsWorld

/-! Read both member names independently. The descriptor reader preserves omitted attributes, so omission cannot satisfy a request for explicit false. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceSymbols
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

abbrev Tokens := ResourceStack.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Program where
  | registry (k : Family)
  | shared (left right : Family)
  | descriptor (value property : Family) (fields : ResourceInspect.Fields)
  deriving Repr, Lean.ToExpr

def Program.foreign : Program → Bool
  | .shared .. => true
  | _ => false

def Program.helper : Program → Bool
  | .descriptor .. => true
  | _ => false

open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)
open ResourceInspect.Parse (same verify)
open JsProof.Test262.Runtime (Lexeme)

def family : String → Option Family
  | "dispose" => some .sync
  | "asyncDispose" => some .async
  | _ => none

def member (name : String) (ts : Tokens) : Option (Family × Tokens) := do
  let (x,t) ← word (← take [.word name,.dot] ts)
  return (← family x,t)

def shared (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "OSymbol",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.dot,.word "Symbol",.semi] ts
  let (k,t) ← member "Symbol" (← take same t)
  let (j,t) ← member "OSymbol" (← take [.comma] t)
  guard (← assertionEnd t).isEmpty
  return .shared k j

def registry (ts : Tokens) : Option Program := do
  let t ← take (same ++ [.word "Symbol",.dot,.word "keyFor",.lp]) ts
  let (k,t) ← member "Symbol" t
  let t ← take [.rp,.comma,.word "undefined"] t
  guard (← assertionEnd t).isEmpty
  return .registry k

def descriptor (ts : Tokens) : Option Program := do
  let (k,t) ← member "Symbol" (← take (same ++ [.word "typeof"]) ts)
  let t ← take [.comma,.str (ascii "symbol")] t
  let t ← take (verify ++ [.word "Symbol",.comma]) (← assertionEnd t)
  let ⟨.str field,_⟩ :: t := t | none
  let j ← if field = ascii "dispose" then some Resources.Kind.sync else
    if field = ascii "asyncDispose" then some .async else none
  let t ← take [.comma,.lc] t
  return .descriptor k j (← ResourceInspect.Parse.fields j 4 {} t)

def parse (ts : Tokens) := shared ts <|> registry ts <|> descriptor ts

def frozen (f : ResourceInspect.Fields) : Bool :=
  f.value.isNone && f.writable == some false &&
    f.enumerable == some false && f.configurable == some false

def symbol (h : World) (i : ObjectId) (k : Family) : Option SymbolId := do
  let .symbol v ← load .sync h i (ResourceStack.disposeSymbol k) | none
  return v

def execute : Program → Option Unit
  | .shared k j => do
    let h ← bound
    let .object localCtor ← load .sync h 2 "Symbol" | none
    let .object remote ← load .sync h 2 "OSymbol" | none
    guard (localCtor ≠ remote)
    let a ← symbol h localCtor k
    let b ← symbol h remote j
    guard (a = b)
  | .registry k => do
    guard (load .sync realm 2 "Symbol" = some (.object 19))
    guard (load .sync realm 19 "keyFor" = some (.object 23))
    let a ← symbol realm 19 k
    guard (registryKey [] a = none)
    guard (load .sync realm 2 "undefined" = some .undef)
  | .descriptor k j fields => do
    guard (load .sync realm 2 "Symbol" = some (.object 19))
    let a ← symbol realm 19 k
    guard (IntrinsicType.typeOf (callable realm) (.symbol a) = str "symbol")
    let o ← realm.node 19
    guard (o.own (key (ResourceStack.disposeSymbol j)) = some (fixed (.symbol (marker j))))
    guard (frozen fields)

end JsProof.Test262.ResourceSymbols
