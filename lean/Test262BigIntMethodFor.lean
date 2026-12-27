import Test262BigIntMethodRead

/-! Radix loops have no mutable captured objects. The diagnostic
expression can append only the current primitive radix to a string.
Array iteration is restricted to a dense literal and pristine built-ins. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.BigIntMethod.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntConversion.Parser (literal big)
open Values (Datum)

def loopExpr (variableName : String) : Reader Int
  | .lp :: xs => do
    let (z,.rp :: .dot :: .word "toString" :: .lp :: .word r :: .rp :: rest) ← big xs | none
    guard (r = variableName)
    return (z,rest)
  | _ => none

def row (name : String) : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (z,.comma :: .text text :: rest) ← loopExpr name xs | none
    return (⟨z,.value (.text text)⟩,← close (some name) rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let fault ← BigIntWidth.Parser.fault {} error
    let (z,rest) ← loopExpr name xs
    let tail ← blockEnd rest
    return (⟨z,.error fault⟩,← close (some name) tail)
  | _ => none

def rows (name : String) : Nat → Reader (List Row)
  | _,.rc :: tail => some ([],tail)
  | 0,_ => none
  | n+1,xs => do
    let (next,tail) ← row name xs
    let (later,rest) ← rows name n tail
    return (next :: later,rest)

def entries : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,xs => do
    let (d,tail) ← literal xs
    match tail with
    | .rb :: rest => return ([d],rest)
    | .comma :: xs =>
      let (others,rest) ← entries n xs
      return (d :: others,rest)
    | _ => none

def alphabetTest (outer inner : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word i :: .dot :: .word "toString" :: .lp :: .word r :: .rp :: .comma ::
    .word "String" :: .dot :: .word "fromCharCode" :: .lp :: .word "Number" :: .lp ::
    .word j :: .sign false :: .bigint (.ofNat offset) :: .rp :: .rp :: .rp :: .semi ::
    .rc :: .rc :: tail => do
      guard (i = inner ∧ j = inner ∧ r = outer)
      return (offset,tail)
  | _ => none

def counted (env : Scope) (name : String) (lo hi : Nat) : Reader Statement
  | .word "for" :: .lp :: .word "let" :: .word inner :: .gt ::
    .bigint (.ofNat first) :: .semi :: .word i :: .logical .coalesce ::
    .word bound :: .semi :: .word j :: .question :: .rp :: .lc :: xs => do
      guard (Realm.scriptIdentifier inner && env.fresh inner && inner != name &&
        i == inner && j == inner && bound == name)
      let (offset,tail) ← alphabetTest name inner xs
      return (.alphabet lo hi first offset,tail)
  | xs => do
    let (checks,rest) ← rows name xs.length xs
    guard (!checks.isEmpty)
    return (.interval lo hi checks,rest)

def loopBody (env : Scope) : Reader Statement
  | .lp :: .word "let" :: .word name :: xs => do
    guard (Realm.scriptIdentifier name && env.fresh name)
    match xs with
    | .gt :: .decimal lo :: .semi :: .word lower :: .word "<=" :: .decimal hi ::
        .semi :: .word next :: .question :: .rp :: .lc :: xs =>
      guard (name = lower ∧ name = next)
      counted env name lo hi xs
    | .word "of" :: .lb :: xs =>
      let (values,.rp :: .lc :: xs) ← entries xs.length xs | none
      let (checks,tail) ← rows name xs.length xs
      guard (!checks.isEmpty)
      return (.each values checks,tail)
    | _ => none
  | _ => none

end JsProof.Test262.BigIntMethod.Parser
