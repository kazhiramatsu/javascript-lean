import Test262StringIndexHooksRun
import Test262StringPatternSyntax

/-! The only computed key is the intrinsic Symbol.toPrimitive.
Property definitions have no effects and cannot repeat. The free
names of every function body are checked against the two bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringIndexHooks
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := DataViewNumericScan.lexAll

def validName (id : String) := StringPattern.Parser.safe id &&
  !["Object","Symbol","TypeError","Test262Error","assert","undefined"].contains id

def header : Reader Names
  | .word "function"::.word poison::.lp::.rp::.lc::.word "throw"::.word "new"::ts => do
    let .word "Test262Error"::.lp::.rp::.semi::.rc::.word "function"::.word custom::ts := ts | none
    let .lp::.rp::.lc::.rc::rest := ts | none
    guard (validName poison && validName custom && poison != custom)
    return (⟨poison,custom⟩,rest)
  | _ => none

def body (names : Names) : Reader Body
  | .word "return"::.decimal n::.semi::.rc::t => do
    guard (n ≤ 9007199254740991)
    return (.give (.number (.ofNat n)),t)
  | .word "return"::.text s::.semi::.rc::t => some (.give (.text s),t)
  | .word "return"::.lc::.rc::.semi::.rc::t => some (.fresh,t)
  | .word "return"::.word "Object"::.lp::.decimal n::.rp::.semi::.rc::t => do
    guard (n ≤ 9007199254740991)
    return (.box n,t)
  | .word "throw"::.word "new"::.word name::.lp::.rp::.semi::.rc::t => do
    guard (name = names.custom)
    return (.custom,t)
  | _ => none

def field (names : Names) : Reader Field
  | .word "function"::.lp::.rp::.lc::t => do
    let (b,t) ← body names t
    return (.method b,t)
  | .word "undefined"::t => some (.data .undef,t)
  | .word "null"::t => some (.data .null,t)
  | .decimal n::t => do
    guard (n ≤ 9007199254740991)
    return (.data (.number (.ofNat n)),t)
  | .lc::.rc::t => some (.inert,t)
  | .word id::t => do
    guard (id = names.poison)
    return (.poison,t)
  | _ => none

def assign (p : Hooks) (k : DataViewBytes.HookName) (v : Field) : Option Hooks := do
  match k with
  | .valueOf =>
    guard p.numeric.isNone
    return {p with numeric := some v}
  | .toString =>
    guard p.string.isNone
    return {p with string := some v}
  | .toPrimitive =>
    guard p.exotic.isNone
    return {p with exotic := some v}

def hooks (names : Names) : Nat → Hooks → Reader Hooks
  | _,p,.rc::t => some (p,t)
  | 0,_,_ => none
  | n+1,p,ts => do
    let (k,.colon::t) ← DataViewBytes.Parser.hook ts | none
    let (v,rest) ← field names t
    let next ← assign p k v
    match rest with
    | .rc::t => return (next,t)
    | .comma::t => hooks names n next t
    | _ => none

end JsProof.Test262.StringIndexHooks
