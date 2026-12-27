import Test262TypedArrayUpdateScope

/-! Pure descriptor literals. Each attribute occurs at most once.
The getter and setter bodies are fully parsed, but can never be invoked
by an indexed definition. Their fresh function identities therefore
need only be distinct from each other and the other projected aliases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayUpdate.Parser
open Objects
open Objects.Properties (Fields)
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (safe)
open TypedArrayIndex.Parser (key literal)

def boolean : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def accessor (getter : Bool) : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: rest => some rest
  | .word "function" :: .lp :: .word name :: .rp :: .lc :: .rc :: rest =>
    if !getter && safe name then some rest else none
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: xs => do
    guard getter
    let (_,.semi :: .rc :: rest) ← literal xs | none
    return rest
  | _ => none

def slot (s : Scope) (d : Fields) : Reader Fields
  | .word "value" :: .colon :: xs => do
    guard d.value.isNone
    let (v,tail) ← value s xs
    return ({d with value := some v},tail)
  | .word "writable" :: .colon :: xs => do
    guard d.writable.isNone
    let (b,tail) ← boolean xs
    return ({d with writable := some b},tail)
  | .word "configurable" :: .colon :: xs => do
    guard d.configurable.isNone
    let (b,tail) ← boolean xs
    return ({d with configurable := some b},tail)
  | .word "enumerable" :: .colon :: xs => do
    guard d.enumerable.isNone
    let (b,tail) ← boolean xs
    return ({d with enumerable := some b},tail)
  | .word "get" :: .colon :: xs => do
    guard d.getter.isNone
    return ({d with getter := some (some 2)},← accessor true xs)
  | .word "set" :: .colon :: xs => do
    guard d.setter.isNone
    return ({d with setter := some (some 3)},← accessor false xs)
  | _ => none

def fields (s : Scope) : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | _+1,d,.rc :: rest => if d.valid then some (d,rest) else none
  | n+1,d,xs => do
    let (next,tail) ← slot s d xs
    match tail with
    | .rc :: rest => if next.valid then return (next,rest) else none
    | .comma :: rest => fields s n next rest
    | _ => none

def description (s : Scope) : Reader Input
  | .lc :: xs => do
    let (d,tail) ← fields s 7 {} xs
    return (.literal d,tail)
  | .word name :: tail => if s.captured == some name then some (.captured,tail) else none
  | _ => none

def invoke (s : Scope) : Reader (Key × Event)
  | .word "Reflect" :: .dot :: .word "set" :: .lp :: .word dst :: .comma :: xs => do
    guard (s.sample == dst)
    let (k,.comma :: xs) ← key xs | none
    let (v,.rp :: rest) ← value s xs | none
    return ((k,.set v),rest)
  | .word api :: .dot :: .word "defineProperty" :: .lp :: .word dst :: .comma :: xs => do
    guard ((api == "Reflect" || api == "Object") && s.sample == dst)
    let (k,.comma :: xs) ← key xs | none
    let (d,.rp :: rest) ← description s xs | none
    return ((k,.define (api == "Object") d),rest)
  | _ => none

def direct (s : Scope) : Reader (Key × Event)
  | .word dst :: .lb :: xs => do
    guard (s.sample == dst)
    let (k,.rb :: .gt :: xs) ← key xs | none
    let (v,rest) ← value s xs
    return ((k,.set v),rest)
  | _ => none

end JsProof.Test262.TypedArrayUpdate.Parser
