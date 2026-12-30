import Test262DateSetterEffectsHistory
import Test262FunctionAliasChunk

/-! Only direct setter calls and ordinary object literals are admitted.
The assignment at the end of a function body is terminated by either a
semicolon or ASI at the closing brace. A fallthrough returns undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := FunctionAlias.lex

def selector : String → Option Setter
  | "setDate" => some (.regular false .date)
  | "setUTCDate" => some (.regular true .date)
  | "setFullYear" => some (.regular false .fullYear)
  | "setUTCFullYear" => some (.regular true .fullYear)
  | "setHours" => some (.regular false .hours)
  | "setUTCHours" => some (.regular true .hours)
  | "setMilliseconds" => some (.regular false .milliseconds)
  | "setUTCMilliseconds" => some (.regular true .milliseconds)
  | "setMinutes" => some (.regular false .minutes)
  | "setUTCMinutes" => some (.regular true .minutes)
  | "setMonth" => some (.regular false .month)
  | "setUTCMonth" => some (.regular true .month)
  | "setSeconds" => some (.regular false .seconds)
  | "setUTCSeconds" => some (.regular true .seconds)
  | "setYear" => some .legacy
  | _ => none

def endBody : Tokens → Option Tokens
  | ⟨.semi,_⟩::⟨.rc,_⟩::⟨.rc,_⟩::t
  | ⟨.rc,_⟩::⟨.rc,_⟩::t => some t
  | _ => none

def sourceArg (late : Bool) : Tokens → Option (Input × Tokens)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.lc,_⟩::⟨.word "valueOf",_⟩::⟨.colon,_⟩::⟨.word "function",_⟩::
    ⟨.lp,_⟩::⟨.rp,_⟩::⟨.lc,_⟩::⟨.word key,_⟩::⟨.eq,_⟩::⟨.number n,_⟩::ts => do
    guard (n ≤ 9007199254740991)
    guard (key == "global" || (late && key == "secondGlobal"))
    return (.object ⟨key == "secondGlobal",n⟩,← endBody ts)
  | _ => none

def args (late : Bool) : Nat → Tokens → Option (List Input × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← sourceArg late ts
    match t with
    | ⟨.comma,_⟩::rest =>
      let (tail,u) ← args late n rest
      return (a::tail,u)
    | ⟨.rp,_⟩::⟨.semi,_⟩::rest => return ([a],rest)
    | _ => none

def compare (k : String) : Tokens → Option (Nat × Tokens)
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::⟨.word j,_⟩::
    ⟨.comma,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::t => do
    guard (k == j && n ≤ 9007199254740991)
    return (n,t)
  | _ => none

def constructorInput : Tokens → Option (Bool × Tokens)
  | ⟨.number 0,_⟩::t => some (false,t)
  | ⟨.word "NaN",_⟩::t => some (true,t)
  | _ => none

def one (late : Bool) : Tokens → Option (Row × Tokens)
  | ⟨.word "date",_⟩::⟨.eq,_⟩::⟨.word "new",_⟩::⟨.word "Date",_⟩::⟨.lp,_⟩::t => do
    let (bad,⟨.rp,_⟩::⟨.dot,_⟩::⟨.word name,_⟩::⟨.lp,_⟩::rest) ← constructorInput t | none
    let m ← selector name
    guard (m.name == name)
    let (xs,u) ← args late m.arity rest
    let (n,u) ← compare "global" u
    if late then
      if let some (b,tail) := compare "secondGlobal" u then
        return (⟨bad,m,xs,n,some b⟩,tail)
    return (⟨bad,m,xs,n,none⟩,u)
  | _ => none

end JsProof.Test262.DateSetterEffects
