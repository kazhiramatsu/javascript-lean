import Test262JSONStringEscapesLex

/-! The dictionary, each fresh array expression, the computed name
and the value of the serialized property are all read from source.
The loop message uses one character code and a base-16 conversion.
Nonempty one-unit keys and the input bound make this inert. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONStringEscapes
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JSONEscapeDictionary (Entries)

def entries : Nat → Reader Entries
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,.str [u] :: .colon :: .str code :: ts => do
    guard (u ≤ 65535 && !code.isEmpty)
    match ts with
    | .rc :: tail => return ([([u],code)],tail)
    | .comma :: ts =>
      let (more,tail) ← entries n ts
      guard (!more.any fun p => p.1 == [u])
      return (([u],code)::more,tail)
    | _ => none
  | _+1,_ => none

def columns (table : String) : Nat → Reader Env
  | 0,_ => none
  | n+1,.word "var" :: .word name :: .eq :: .word "Object" :: .dot :: .word method :: ts => do
    guard (method = "keys" ∨ method = "values")
    let ts ← consume [.lp,.word table,.rp,.dot] ts
    let (rev,ts) := match ts with
      | .word "reverse" :: .lp :: .rp :: .dot :: rest => (true,rest)
      | _ => (false,ts)
    let ts ← consume [.word "join",.lp,.str [],.rp,.semi] ts
    let (more,rest) ← columns table n ts
    return ((name,⟨method == "values",rev⟩)::more,rest)
  | _+1,ts => some ([],ts)

def diagnostic (table unit : String) : Input → Option Input
  | .comma :: .str _ :: .plus :: ts => do
    let .str _ :: ts ← consume [.word unit,.dot,.word "charCodeAt",.lp,.number 0,.rp,
      .dot,.word "toString",.lp,.number 16,.rp,.plus] ts | none
    consume [.plus,.word table,.lb,.word unit,.rb,.rp,.semi] ts
  | ts => PrototypeGlobals.finish ts

def body (table json : String) (scope : List String) : Reader Nat
  | .word "for" :: .lp :: .word "var" :: .word unit :: ts => do
    let .word count :: .eq :: ts ← consume [.word "in",.word table,.rp,.lc,.word "var"] ts | none
    guard (BoundInvocation.distinct (unit::count::scope))
    let .number n :: ts ← consume [.word json,.dot,.word "split",.lp,.word table,.lb,.word unit,
      .rb,.rp,.dot,.word "length",.minus,.number 1,.semi,.word "assert",.dot,.word "sameValue",
      .lp,.word count,.comma] ts | none
    let .rc :: tail ← diagnostic table unit ts | none
    return (n,tail)
  | _ => none

def parse (tokens : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word table :: .eq :: .lc :: ts := separated tokens | none
  let (xs,.semi :: ts) ← entries 129 ts | none
  guard (!xs.isEmpty)
  let (env,.word "var" :: .word json :: .eq :: ts) ← columns table 17 ts | none
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp,.lc,.lb] ts
  let (key,.rb :: .colon :: ts) ← expression env 65 ts | none
  let (text,.rc :: .rp :: .semi :: ts) ← expression env 65 ts | none
  let (count,ts) ← body table json (table::json::env.map Prod.fst) ts
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word json,
    .comma,.word "#template"] ts
  let (result,ts) ← interpolation env 33 ts
  let [] ← PrototypeGlobals.finish ts | none
  return ⟨xs,key,text,count,result⟩

end JsProof.Test262.JSONStringEscapes
