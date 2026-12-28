import Test262RegExpGuardRun
import Test262RegExpGuardScan

/-! Read both null guards and the complete diagnostic throw bodies.
In a capture loop, initializer, condition, update, both array-index
expressions and any diagnostic index interpolation must use the same
fresh variable. Postfix increment requires adjacency to its operand
across line restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpGuard.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open RegExpIdentity.Parser (localName)

inductive Index where
  | direct (n : Nat)
  | variableName (name : String)
  deriving DecidableEq

def index : Reader Index
  | .decimal n :: tail => if n < 1024 then some (.direct n,tail) else none
  | .word id :: tail => some (.variableName id,tail)
  | _ => none

def condition (name : String) : Reader (Index × Text)
  | .word "if" :: .lp :: .lp :: .word first :: .equal true false :: .word "null" :: .rp ::
      .word "||" :: .lp :: .word second :: .lb :: xs => do
    guard (first = name ∧ second = name)
    let (key,.rb :: .word "!==" :: .text expected :: .rp :: .rp :: .lc :: ts) ← index xs | none
    return ((key,expected),ts)
  | _ => none

def message (i : Index) : Tokens → Option Tokens
  | .text _ :: .sign false :: .word name :: .sign false :: .text _ :: .sign false :: xs => do
    guard (i = .variableName name)
    return xs
  | .text _ :: .sign false :: xs => some xs
  | _ => none

def diagnostic (name : String) (i : Index) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: ts => do
    let .lp :: .word first :: .logical .andOp :: .word second :: .lb :: rest ←
      message i ts | none
    guard (first = name ∧ second = name)
    let (j,.rb :: .rp :: .rp :: .semi :: .rc :: tail) ← index rest | none
    guard (i = j)
    return tail
  | _ => none

def entry (name : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let ((.direct n,s),xs) ← condition name ts | none
  return (.entry n s,← diagnostic name (.direct n) xs)

def interval (name : String) : Reader Probe
  | .word "for" :: .lp :: .word "var" :: .word id :: .gt :: .decimal first :: .semi ::
      .word ref :: .word "<=" :: .decimal stop :: .semi :: .word inc :: .question ::
      .rp :: .lc :: xs => do
    guard (localName [name] id ∧ id = ref ∧ id = inc ∧ first ≤ stop ∧ stop < 1024)
    let ((.variableName current,s),tail) ← condition name xs | none
    guard (current = id)
    let .rc :: rest ← diagnostic name (.variableName id) tail | none
    return (.interval first stop s,rest)
  | _ => none

def probes (name : String) : Nat → Reader (List Probe)
  | k+1 => fun ts => do
    let some (q,xs) := entry name ts <|> interval name ts | return ([],ts)
    let (qs,tail) ← probes name k xs
    return (q :: qs,tail)
  | 0 => fun ts => some ([],ts)

end JsProof.Test262.RegExpGuard.Parser
