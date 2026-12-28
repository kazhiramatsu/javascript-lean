import Test262RegExpClosureTerms

/-! Ordinary object literals, parameterless methods, accessors and
two-argument script helpers. The helper has no observable this or
arguments object. There is no dynamic code, spread or computed key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpClosures.Parser
open Objects (Key)
open TypedArrayBrands (Tokens Reader)
open BoxedMethod.Parser (literal)
open PrimitiveHome (key)

def fieldName : String → Option Key
  | "exec" => some Objects.RegExpExec.execKey
  | "flags" => some Objects.Strings.Protocol.flags
  | "global" => some (key "global")
  | name => property name

def field : Reader (Key × Entry)
  | .word "get" :: .word name :: .lp :: .rp :: .lc :: ts => do
    let (b,tail) ← body {receiver := true} 16 ts
    return ((← fieldName name,.accessor false b),tail)
  | .word "get" :: .decimal 0 :: .lp :: .rp :: .lc :: ts => do
    let (b,tail) ← body {receiver := true} 16 ts
    return ((Objects.RegExpExec.zeroKey,.accessor false b),tail)
  | .word "set" :: .word name :: .lp :: .word param :: .rp :: .lc :: ts => do
    guard (safe param)
    let (b,tail) ← body ⟨[param],true⟩ 16 ts
    return ((← fieldName name,.accessor true b),tail)
  | .word "exec" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: ts
  | .word "exec" :: .lp :: .rp :: .lc :: ts => do
    let (b,tail) ← body {receiver := true} 16 ts
    return ((Objects.RegExpExec.execKey,.method b),tail)
  | .word name :: .colon :: ts => do
    let (d,tail) ← literal ts
    return ((← fieldName name,.data d),tail)
  | _ => none

def fields : Nat → Reader Fields
  | _,.rc :: xs => some ([],xs)
  | n+1,ts => do
    let (item,xs) ← field ts
    match xs with
    | .rc :: tail => return ([item],tail)
    | .comma :: more =>
      let (rest,tail) ← fields n more
      return (item :: rest,tail)
    | _ => none
  | _,_ => none

def init : Reader Initializer
  | .lc :: ts => do
    let (fs,tail) ← fields 12 ts
    return (.object fs,tail)
  | ts => do
    if let .word name :: xs := ts then
      if let some p := RegExpSyntax.literal name then return (.regexp p,xs)
    let (v,tail) ← value {} ts
    return (.value v,tail)

def declaration : Reader Statement
  | .word "var" :: .word name :: .semi :: tail => do
    guard (safe name)
    return (.binding name (.value (.datum .undef)),tail)
  | .word "var" :: .word name :: .gt :: ts => do
    guard (safe name)
    let (v,.semi :: tail) ← init ts | none
    return (.binding name v,tail)
  | .word "function" :: .word name :: .lp :: .word a :: .comma ::
      .word b :: .rp :: .lc :: ts => do
    guard (safe name ∧ safe a ∧ safe b ∧ a ≠ b)
    let (f,tail) ← body ⟨[a,b],false⟩ 16 ts
    return (.binding name (.function f),tail)
  | .word name :: .dot :: .word "exec" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: ts => do
    guard (safe name)
    let (f,.semi :: tail) ← body {receiver := true} 16 ts | none
    return (.update name f,tail)
  | _ => none

def helper : Reader Statement
  | .word name :: .lp :: ts => do
    guard (safe name)
    let (x,.comma :: tail) ← literal ts | none
    let (y,.rp :: .semi :: rest) ← literal tail | none
    return (.helper name x y,rest)
  | _ => none

end JsProof.Test262.RegExpClosures.Parser
