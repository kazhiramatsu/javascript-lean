import Test262HTMLDDAReflectScan

/-! A grammar for the common assertion forms. Values are independent
of observations. Restrict operators to the signed small literal fragment
and each descriptor literal to the explicitly present fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V num flag)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Lexeme)

def stringKey (s : String) := Lexeme.str (Assignments.ascii s)

def small : Reader Nat
  | .number n::t => do guard (n ≤ 1000000000); return (n,t)
  | _ => none

def boolean : Reader Bool
  | .word "true"::t => some (true,t)
  | .word "false"::t => some (false,t)
  | _ => none

def scalar : Reader V
  | .word "undefined"::t => some (.undef,t)
  | .word "null"::t => some (.primitive .null,t)
  | .word "true"::t => some (flag true,t)
  | .word "false"::t => some (flag false,t)
  | .word "NaN"::t => some (nan,t)
  | .str s::t => some (.primitive (.text s),t)
  | .minus::.number 0::t => some (negZero,t)
  | .plus::t | t => do
    let (n,t) ← small t
    return (num n,t)

def values (host : Bool) : Nat → Reader (List V)
  | _,.rb::t => some ([],t)
  | 0,_ => none
  | left+1,t => do
    let (v,t) ← match t with
      | .word "$262"::.dot::.word "IsHTMLDDA"::more =>
        if host then some (tagged,more) else none
      | _ => scalar t
    match t with
    | .rb::rest => return ([v],rest)
    | .comma::rest =>
      let (xs,t) ← values host left rest
      return (v::xs,t)
    | _ => none

def array (host : Bool) (ts : Input) : Option (List V × Input) := do
  let .lb::t := ts | none
  values host 16 t

def same (ts : Input) := consume [.word "assert",.dot,.word "sameValue",.lp] ts
def deep (ts : Input) := consume [.word "assert",.dot,.word "deepEqual",.lp] ts

def finish (ts : Input) : Option (Reply × Input) := do
  let .comma::t := ts | none
  let (v,t) ← scalar t
  return (.scalar v,← PrototypeGlobals.finish t)

def expect (expr ts : Input) := do finish (← consume expr (← same ts))

def errorHead (ts : Input) : Option (Reply × Input) := do
  let .word "assert"::.dot::.word "throws"::.lp::.word kind::.comma::t := ts | none
  let err ← match kind with
    | "TypeError" => some Reply.typeError
    | "RangeError" => some Reply.rangeError
    | _ => none
  return (err,← consume [.lp,.rp,.arrow] t)

def args (targetName : String) (k : Lexeme) (ts : Input) :=
  consume [.word "Reflect",.dot,.word "defineProperty",.lp,.word targetName,.comma,k] ts

def field (owner : String) (k : Lexeme) (name : String) (get : Reader α) (ts : Input) :
    Option ((α × Reply) × Input) := do
  let t ← args owner k (← same ts)
  let (v,t) ← get (← consume [.comma,.lc,.word name,.colon] t)
  let (expected,t) ← finish (← consume [.rc,.rp] t)
  return ((v,expected),t)

def invoke (k name : String) (get : Reader α) := field "obj" (stringKey k) name get

def freezeInit (ts : Input) : Option (V × Input) := do
  let (v,t) ← scalar (← consume [.word "obj",.eq,.word "Object",.dot,.word "freeze",
    .lp,.lc,.word "prop",.colon] ts)
  return (v,← consume [.rc,.rp,.semi] t)

def ctor (ts : Input) :=
  consume [.word "new",.word "Proxy",.lp] ts

def trapBody (ts : Input) :=
  consume [.comma,.lc,.word "defineProperty",.lp,.word "t",.comma,.word "id",
    .comma,.word "desc",.rp,.lc] ts

def trapEnd (ts : Input) := consume [.semi,.rc,.rc,.rp,.semi] ts

end JsProof.Test262.HTMLDDAReflect
