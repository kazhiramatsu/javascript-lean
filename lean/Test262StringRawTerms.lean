import Test262StringRawRun

/-! Closed object and array literals. A bag has explicit data
entries or is nullish. Primitive exotic raw bags are excluded.
The only identifier reads in argument position resolve to earlier
declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringRaw.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open StringCalls (Input)
open StringCodes (argument params)

def fresh (env : Scope) (name : String) :=
  env.safe name && !["eval","arguments","assert","String","Symbol","Number","Object",
    "Test262Error","RangeError","TypeError","undefined","NaN","Infinity"].contains name

def fieldKey : Reader Key
  | .word "length"::t => some (Assign.lengthKey,t)
  | .text s::t => if s = Assignments.ascii "__proto__" then none else some (.string s,t)
  | .decimal n::t => if n ≤ 9007199254740991 then some (Assign.indexKey n,t) else none
  | _ => none

def entries (env : Scope) (seen : List Key) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc::t := ts then return ([],t)
    let (k,.colon::t) ← fieldKey ts | none
    guard (!seen.contains k)
    let (v,t) ← argument env t
    match t with
    | .rc::rest => return ([(k,v)],rest)
    | .comma::rest =>
      let (more,tail) ← entries env (k::seen) n rest
      return ((k,v)::more,tail)
    | _ => none

def array (env : Scope) : Nat → Reader (List Input)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rb::t := ts then return ([],t)
    let (x,t) ← argument env ts
    match t with
    | .rb::rest => return ([x],rest)
    | .comma::rest =>
      let (more,tail) ← array env n rest
      return (x::more,tail)
    | _ => none

def literal (env : Scope) : Reader Bag
  | .lc::t => do
    let (xs,t) ← entries env [] 24 t
    return (.fields xs,t)
  | .lb::t => do
    let (xs,t) ← array env 24 t
    return (.array xs,t)
  | .word "undefined"::t => some (.input (.plain (StringCalls.Parser.datum .undef)),t)
  | .word "null"::t => some (.input (.plain (StringCalls.Parser.datum .null)),t)
  | _ => none

def receiver (env : Scope) : Reader Template
  | .lc::.word "raw"::.colon::t => do
    let (raw,.rc::t) ← literal env t | none
    return (.wrapper raw,t)
  | ts => do
    let (x,t) ← argument env ts
    return (.direct x,t)

def invocation (env : Scope) : Reader Call
  | .word "String"::.dot::.word "raw"::.lp::t => do
    let (x,t) ← receiver env t
    match t with
    | .rp::rest => return (⟨x,[]⟩,rest)
    | .comma::rest =>
      let (args,tail) ← params env 32 rest
      return (⟨x,args⟩,tail)
    | _ => none
  | _ => none

def assertion (env : Scope) : Reader (Call × StringCodes.Expected)
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let (c,.comma::.text expected::t) ← invocation env t | none
    return ((c,.text expected),← StringCodes.endAssert t)
  | .word "assert"::.dot::.word "throws"::.lp::.word id::.comma::
      .word "function"::.lp::.rp::.lc::t => do
    let want ← StringCodes.exception id
    let (c,.semi::.rc::t) ← invocation env t | none
    return ((c,want),← StringCodes.endAssert t)
  | _ => none

end JsProof.Test262.StringRaw.Parser
