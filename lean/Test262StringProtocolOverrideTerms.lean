import Test262StringProtocolOverrideRun

/-! Enforce the matching formal, shadowing checks and the order of
the argument assertions. Only one statement may increment the counter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)

def atom : Reader Atom
  | .decimal n::xs => if n ≤ 9007199254740991 then some (.nat n,xs) else none
  | .text s::xs => some (.units s,xs)
  | _ => none

def array : Nat → Reader (List Text)
  | _,.rb::ts => some ([],ts)
  | _,.text s::.rb::ts => some ([s],ts)
  | n+1,.text s::.comma::xs => do
    let (more,ts) ← array n xs
    return (s::more,ts)
  | _,_ => none

def result : Reader Return
  | .lb::ts => do
    let (items,ts) ← array 31 ts
    return (.array items,ts)
  | ts => do
    let (x,ts) ← atom ts
    return (.atom x,ts)

def binary : RegExpProtocol.Kind → Bool
  | .replace | .split => true
  | _ => false

def formals (k : RegExpProtocol.Kind) : Reader (List String)
  | .lp::.word a::.rp::.lc::ts => if binary k then none else some ([a],ts)
  | .lp::.word a::.comma::.word b::.rp::.lc::ts =>
    if binary k then some ([a,b],ts) else none
  | _ => none

def assertion (name : String) : Reader Atom
  | .word "assert"::.dot::.word "sameValue"::.lp::.word x::.comma::ts => do
    guard (x = name)
    let (value,.rp::.semi::xs) ← atom ts | none
    return (value,xs)
  | _ => none

def checks : List String → Reader (List Atom)
  | [],ts => some ([],ts)
  | n::ns,ts => do
    let (x,ts) ← assertion n ts
    let (more,ts) ← checks ns ts
    return (x::more,ts)

def callback (k : RegExpProtocol.Kind) (counter : String) (ts : Tokens) :
    Option (Body × Tokens) := do
  let (names,ts) ← formals k ts
  guard (RegExpCartesian.distinct [counter] names)
  let (expected,.word n::.question::.semi::.word "return"::rest) ← checks names ts | none
  guard (n = counter)
  let (r,.semi::.rc::xs) ← result rest | none
  return (⟨expected,r⟩,xs)

def args (k : RegExpProtocol.Kind) (ts : Tokens) : Option (Objects.Value × Tokens) := do
  if binary k then
    let .comma::more := ts | none
    let (x,.rp::rest) ← atom more | none
    return (x.value,rest)
  else
    let .rp::rest := ts | none
    return (.undef,rest)

def optionalJoin : Reader (Option Text)
  | .dot::.word "join"::.lp::.text sep::.rp::rest => some (some sep,rest)
  | ts => some (none,ts)

def comparison (counter : String) (xs : Tokens) : Option (Compare × Tokens) := do
  let (sep,.comma::xs) ← optionalJoin xs | none
  let (expected,.rp::.semi::xs) ← atom xs | none
  let (.nat n,ts) ← assertion counter xs | none
  return (⟨sep,expected,n⟩,ts)

def headCall (k : RegExpProtocol.Kind) : Reader Text
  | .word "assert"::.dot::.word "sameValue"::.lp::.text s::.dot::.word field::.lp::ts => do
    guard (RegExpProtocol.Parser.kind field = some k)
    return (s,ts)
  | _ => none

def action (counter : String) (k : RegExpProtocol.Kind) (target : String) (ts : Tokens) :
    Option (Action × Tokens) := do
  let (s,.word obj::more) ← headCall k ts | none
  guard (obj = target)
  let (extra,rest) ← args k more
  let (observation,tail) ← comparison counter rest
  return (⟨s,extra,observation⟩,tail)

end JsProof.Test262.StringProtocolOverride
