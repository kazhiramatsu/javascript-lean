import Test262TypedArrayDeleteRun

/-! Read callback setup including repeated configurable poison getters,
dense key lists and zero-initialized ordinary and shared views. Each
computed descriptor key is read before own-key ordering. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayDelete
open Objects
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open TypedArrayFamily (Family)
open TypedArrayDetach.Parser (declaration)
open TypedArrayOrdinary.Parser (Scope Keys)

abbrev lexAll := TypedArrayResizeScan.lexAll

namespace Parser

def getter : Tokens → Option Tokens
  | .lc :: .word "configurable" :: .colon :: .word "true" :: .comma ::
    .word "get" :: .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .text _ :: .rp :: .semi :: .rc :: .rc :: tail => some tail
  | _ => none

def computed (decl : String) : Reader Key
  | .lb :: .text units :: .rb :: .colon :: .word alias :: .comma :: tail =>
    if alias == decl then some (.string units,tail) else none
  | _ => none

def properties (desc : String) : Nat → Reader (List Key)
  | 0,_ => none
  | _+1,.rc :: .rp :: .semi :: tail => some ([],tail)
  | n+1,xs => do
    let (k,rest) ← computed desc xs
    let (ks,tail) ← properties desc n rest
    guard (!(ks.any (fun x => decide (k = x))))
    return (k :: ks,tail)

def traps (alias : String) : Reader (Seed × List String)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word dst :: .comma ::
    .text units :: .comma :: xs => do
    guard (alias == dst)
    let .rp :: .semi :: rest ← getter xs | none
    return ((.traps [.string units],[alias]),rest)
  | xs => do
    let (desc,xs) ← declaration xs
    let .semi :: .word "Object" :: .dot :: .word "defineProperties" :: .lp ::
      .word dst :: .comma :: .lc :: xs ← getter xs | none
    guard (alias == dst)
    let (ks,tail) ← properties desc 9 xs
    guard (!ks.isEmpty)
    return ((.traps ks,[alias,desc]),tail)

def startup : Reader (Seed × List String)
  | .word "TypedArray" :: xs => do
    let (.property true (.fixed key) (.put v) _,tail) ←
      TypedArrayOrdinary.Parser.assignment {} (.word "TypedArray" :: xs) | none
    return ((.named key v,[]),tail)
  | xs => do
    let some (alias,.word "TypedArray" :: .dot :: .word "prototype" :: .semi :: tail) :=
      declaration xs | return ((.empty,[]),xs)
    traps alias tail

def startLoop (ks : Option Keys) (ts : Tokens) : Option (Scope × Tokens) := do
  let some keys := ks | return ({},ts)
  let .word name :: .dot :: .word "forEach" :: .lp :: .lp :: .word formal :: .rp ::
    .word "=>" :: .lc :: tail := ts | none
  guard (name == keys.name)
  return ({keyName := some formal},tail)

def allocation (family : Family) (factory : String) (maker : Option String) (ts : Tokens) :
    Option ((String × Option String × List Datum) × Tokens) := do
  let (label,xs) ← declaration ts
  match xs with
  | .word "new" :: .word "SharedArrayBuffer" :: .lp :: .word kind :: .dot ::
    .word "BYTES_PER_ELEMENT" :: .word "*" :: .decimal n :: .rp :: .semi :: xs =>
    guard (maker.isNone && kind == factory && decide (n ≤ 8))
    let (name,.word "new" :: .word c :: .lp :: .word b :: .rp :: .semi ::
      tail) ← declaration xs | none
    guard (c == factory && b == label)
    return ((name,some label,List.replicate n (TypedArrayIndex.Parser.zero family)),tail)
  | xs =>
    let (data,tail) ← TypedArrayOrdinary.Parser.construct family factory maker xs
    return ((label,none,data),tail)

def initialWrites (s : Scope) (ts : Tokens) : Option ((List TypedArrayOrdinary.Action × Bool) × Tokens) := do
  if let some (op,tail) := TypedArrayOrdinary.Parser.assignment s ts then
    if let some (true,rest) := TypedArrayIndex.Parser.detach s.view tail then
      return (([op],true),rest)
  let (host,tail) ← TypedArrayIndex.Parser.detach s.view ts
  return (([],host),tail)

end Parser
end JsProof.Test262.TypedArrayDelete
