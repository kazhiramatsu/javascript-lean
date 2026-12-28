import Test262ApplyEffectsSyntax

/-!
A closed grammar of array literals, data descriptors, throwing
getters and single-use actual arguments. It preserves elisions and
trailing commas and does not infer values from assertion messages.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

open JsProof.Test262.Runtime (Lexeme)

def primitive : Reader V
  | .number n::ts => some (num n,ts)
  | .word "true"::ts => some (.primitive (.flag true),ts)
  | .word "false"::ts => some (.primitive (.flag false),ts)
  | .word "undefined"::ts => some (.undef,ts)
  | .word "null"::ts => some (.primitive .null,ts)
  | .word "Infinity"::ts => some (.primitive (.number .posInfinity),ts)
  | .word "NaN"::ts => some (.primitive (.number .nan),ts)
  | .str txt::ts => some (.primitive (.text txt),ts)
  | _ => none

def slots : Nat → Reader (List (Option V))
  | 0,_ => none
  | _+1,.rb::ts => some ([],ts)
  | n+1,.comma::ts => do
    let (vs,ts) ← slots n ts
    return (none::vs,ts)
  | n+1,ts => do
    let (v,tail) ← primitive ts
    match tail with
    | .rb::after => some ([some v],after)
    | .comma::after =>
      let (vs,ts) ← slots n after
      return (some v::vs,ts)
    | _ => none

def property : Reader Slot
  | .word "length"::ts => some (.length,ts)
  | .number i::ts => some (.index i,ts)
  | _ => none

def field : Reader (Slot × Entry)
  | .word "get"::ts => do
    let (k,.lp::.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::
      .lp::.rp::.semi::.rc::more) ← property ts | none
    return ((k,.getter),more)
  | ts => do
    let (k,.colon::ts) ← property ts | none
    let (v,after) ← primitive ts
    return ((k,.data v),after)

def fields : Nat → Reader Literal
  | 0,_ => none
  | _+1,.rc::ts => some ([],ts)
  | n+1,ts => do
    let (entry,tail) ← field ts
    match tail with
    | .rc::after => some ([entry],after)
    | .comma::after =>
      let (es,more) ← fields n after
      return (entry::es,more)
    | _ => none

def expectation : String → Option Exception
  | "Test262Error" => some .sentinel
  | "TypeError" => some .typeError
  | _ => none

def message : Stream → Option Stream
  | .comma::.str _::.rp::.semi::ts | .rp::.semi::ts => some ts
  | _ => none

def direct : Stream → Option Program
  | .word "var"::.word "arrayLike"::.eq::.lc::ts => do
    let (es,.semi::.word "assert"::.dot::.word "throws"::.lp::.word error::.comma::rest)
      ← fields 32 ts | none
    let .word "function"::.lp::.rp::.lc::.lp::.word "function"::.lp::.rp::.lc::.rc::.rp::more := rest
      | none
    let .dot::.word "apply"::.lp::.word "null"::.comma::.word "arrayLike"::.rp::.semi::.rc::tail := more
      | none
    let [] ← message tail | none
    return .direct es (← expectation error)
  | _ => none

def argument : Reader Input
  | .rp::ts => some (.omitted,ts)
  | .comma::.lc::ts => do
    let (es,.rp::tail) ← fields 32 ts | none
    return (.fields es,tail)
  | .comma::.word "Symbol"::.lp::.rp::.rp::ts => some (.primitive (.symbol 1),ts)
  | .comma::ts => do
    let (v,.rp::tail) ← primitive ts | none
    return (.primitive v,tail)
  | _ => none

def throwsCase : Reader ThrowCase
  | .word "assert"::.dot::.word "throws"::.lp::.word name::.comma::.lp::.rp::.arrow::.lc::ts => do
    let .word "Reflect"::.dot::.word "apply"::.lp::.word "fn"::.comma::.word "null"::rest := ts
      | none
    let (v,.semi::.rc::tail) ← argument rest | none
    return (⟨v,← expectation name⟩,← message tail)
  | _ => none

def finalCount : Stream → Option Nat
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "count"::.comma::.number n::ts => do
    let [] ← message ts | none
    return n
  | _ => none

def throwsList : Nat → Stream → Option (List ThrowCase × Nat)
  | 0,_ => none
  | n+1,ts => do
    if let some count := finalCount ts then return ([],count)
    let (p,rest) ← throwsCase ts
    let (ps,count) ← throwsList n rest
    return (p::ps,count)

def rejects : Stream → Option Program
  | .word "let"::.word "count"::.eq::.number 0::.semi::.word "function"::.word "fn"::ts => do
    let .lp::.rp::.lc::.word "count"::.increment::.semi::.rc::rest := ts | none
    let (ps,count) ← throwsList 32 rest
    guard (!ps.isEmpty)
    return .rejects ps count
  | _ => none

end JsProof.Test262.ApplyEffects
