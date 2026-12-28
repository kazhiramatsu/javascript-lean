import Test262RegExpCoercionRealm
import Test262StringSplitOrderTerms
import Test262RegExpIdentityInput

/-! Primitive literals, zero-argument expression bodies, string
wrappers, and closed conversion methods. A suppressed toString is an
own non-callable data property. Prohibit a duplicate toString even if
the later member would never run. All arguments parse to completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCoercion.Parser
open TypedArrayBrands (Reader Tokens)
open StringSplitOrder.Parser (entries)
open RegExpIdentity.Parser (explicit localName endOf)
open BigIntMethod.Parser (blockEnd)

def immediate (grouped : Bool) : Reader Argument := fun ts => do
  let .word "function" :: .lp :: .rp :: .lc :: .word "return" :: tail := ts | none
  let (d,xs) ← StringSplit.Parser.primitive tail
  match grouped,← blockEnd xs with
  | true,.rp :: .lp :: .rp :: rest | false,.lp :: .rp :: rest => return (.immediate d,rest)
  | _,_ => none

def argument (used : List String) : Reader Argument
  | .lc :: .rc :: .dot :: .word name :: xs => do
    guard (Realm.scriptIdentifier name)
    return (.missing name,xs)
  | .lc :: .word "toString" :: .colon :: .word "void" :: .decimal 0 :: .comma :: xs => do
    let (fs,tail) ← entries [Objects.Conversion.toStringKey] 3 xs
    return (.suppressed fs,tail)
  | .lc :: xs => do
    let (fs,tail) ← entries [] 4 xs
    return (.closed (.object fs),tail)
  | .word "new" :: .word "Object" :: .lp :: .text s :: .rp :: xs =>
    some (.boxed s,xs)
  | ts => do
    if let some rest := RegExpIdentity.Parser.emptyCall ts then return (.absent .empty,rest)
    if let .lp :: xs := ts then return ← immediate true xs
    if let .word "function" :: _ := ts then return ← immediate false ts
    if let some (d,tail) := StringSplit.Parser.primitive ts then
      if d = .undef then
        let (form,rest) ← explicit used ts
        return (.absent form,rest)
      return (.closed (.literal d),tail)
    let (form,rest) ← explicit used ts
    return (.absent form,rest)

def noneGiven : Invocation := ⟨.absent .omitted,.absent .omitted⟩

def args (used : List String) : Reader Invocation
  | .rp :: xs => some (noneGiven,xs)
  | ts => do
    let (p,tail) ← argument used ts
    match tail with
    | .rp :: xs => return (⟨p,.absent .omitted⟩,xs)
    | .comma :: rest =>
      let (f,.rp :: xs) ← argument used rest | none
      return (⟨p,f⟩,xs)
    | _ => none

def invocation (used : List String) : Reader Invocation
  | .word "new" :: .word "RegExp" :: .lp :: xs
  | .word "RegExp" :: .lp :: xs => args used xs
  | .word "new" :: .word "RegExp" :: xs => some (noneGiven,xs)
  | _ => none

end JsProof.Test262.RegExpCoercion.Parser
