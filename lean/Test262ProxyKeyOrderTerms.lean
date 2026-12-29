import Test262ProxyKeyOrderRun

/-! A single fresh Symbol identity can be named in the property
initializers and expected list. Decimal index expressions and quoted
strings remain distinct until conversion to property keys. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open Assignments (ascii)

abbrev lexAll := BoundInvocation.lexAll

def names (xs : List String) : Bool :=
  BoundInvocation.distinct xs && xs.all PreventAbrupt.localName

def stringKey (s : Values.Text) : Option Key := do
  guard (s != ascii "__proto__")
  return .string s

def reference (symbol : String) : Reader Key
  | .dot :: .word property :: rest => do
    return (← stringKey (ascii property),rest)
  | .lb :: .word alias :: .rb :: rest => do
    guard (alias == symbol)
    return (.symbol 0,rest)
  | .lb :: .number index :: .rb :: rest => do
    guard (index < 4294967295)
    return (Assign.indexKey index,rest)
  | .lb :: .str name :: .rb :: rest => do return (← stringKey name,rest)
  | _ => none

def entries (base symbol : String) : Nat → Reader (List Entry)
  | 0,_ => none
  | fuel+1,.word current :: ts => do
    if current != base then return ([],.word current :: ts)
    let (k,.eq :: .number n :: .semi :: rest) ← reference symbol ts | none
    let (more,tail) ← entries base symbol fuel rest
    return ((k,n)::more,tail)
  | _,_ => none

def level : String → Option Integrity.Level
  | "freeze" => some .frozen
  | "seal" => some .sealed
  | _ => none

def before (base : String) : Reader (Option Integrity.Level)
  | .word "Object" :: .dot :: .word name :: ts => do
    let rest ← consume [.lp,.word base,.rp,.semi] ts
    return (some (← level name),rest)
  | ts => some (none,ts)

def push (log k : String) (ts : Input) :=
  consume [.word log,.dot,.word "push",.lp,.word k,.rp,.semi] ts

def callback (log method arg k : String) (ts : Input) : Option (Trap × Input) := do
  match method,ts with
  | "getOwnPropertyDescriptor", .rp :: .lc :: body =>
    guard (names [log,arg,k])
    match ← push log k body with
    | .rc :: rest => return (.hide,rest)
    | xs =>
      let rest ← consume [.word "return",.word "Reflect",.dot,.word method,.lp,
        .word arg,.comma,.word k,.rp,.semi,.rc] xs
      return (.read,rest)
  | "defineProperty",.comma :: .word d :: .rp :: .lc :: body =>
    guard (names [log,arg,k,d])
    let rest ← consume [.word "return",.word "Reflect",.dot,.word method,.lp,.word arg,
      .comma,.word k,.comma,.word d,.rp,.semi,.rc] (← push log k body)
    return (.define,rest)
  | _,_ => none

def create (base log : String) : Reader Trap := fun ts => do
  let .word method :: .colon :: .word "function" :: .lp :: .word arg :: .comma ::
      .word k :: tail ← consume [.word "new",.word "Proxy",.lp,.word base,.comma,.lc] ts | none
  let (trap,rest) ← callback log method arg k tail
  let closing := match rest with | .comma :: endTokens => endTokens | _ => rest
  return (trap,← consume [.rc,.rp,.semi] closing)

end JsProof.Test262.ProxyKeyOrder
