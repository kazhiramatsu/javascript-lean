import Test262DateInstantEdgeOperation
import Test262StringLiteralScan
import Test262GlobalNames

/-! Declarations and the block-local invalid Date check. ASI is
admitted only when a complete initializer ending in a right parenthesis
is followed by a new lexical declaration after a line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def noBreak : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "=>",_,true⟩ :: _ => false
  | _::ts => noBreak ts

def kinds (canEnd : Bool) : Lex.Tokens → Tokens
  | [] => []
  | ⟨.word "const",_,true⟩ :: ts =>
    (if canEnd then [.semi] else []) ++ .word "const" :: kinds false ts
  | ⟨.word "let",_,true⟩ :: ts =>
    (if canEnd then [.semi] else []) ++ .word "let" :: kinds false ts
  | ⟨.rp,_,_⟩ :: ts => .rp :: kinds true ts
  | tok :: ts => tok.kind :: kinds false ts

def localName (k : String) := Realm.scriptIdentifier k && k != "Temporal"

def integer : Tokens → Option (Int × Tokens)
  | .sign true :: .decimal n :: ts => some (-Int.ofNat n,ts)
  | .decimal n :: ts => some (Int.ofNat n,ts)
  | _ => none

def initialValue : Tokens → Option (Init × Tokens)
  | .word "new" :: .word "Date" :: .lp :: ts => do
    let (z,.rp :: .dot :: .word "toTemporalInstant" :: .lp :: .rp :: .semi :: rest)
      ← integer ts | none
    return (.date z,rest)
  | .word "new" :: .word "Temporal" :: .dot :: .word "Instant" :: .lp ::
      .bigint n :: .rp :: .semi :: ts => some (.instant n,ts)
  | .word "new" :: .word "Temporal" :: .dot :: .word "Instant" :: .lp ::
      .sign true :: .bigint n :: .rp :: .semi :: ts => some (.instant (-n),ts)
  | .word "Temporal" :: .dot :: .word "Duration" :: .dot :: .word "from" :: .lp ::
      .lc :: .word "nanoseconds" :: .colon :: ts => do
    let (z,.rc :: .rp :: .semi :: rest) ← integer ts | none
    return (.duration z,rest)
  | _ => none

def declarations : Nat → Tokens → Option (Decls × Tokens)
  | _,.lc :: ts => some ([],ts)
  | fuel+1,.word mode :: .word k :: .gt :: ts => do
    guard ((mode == "const" || mode == "let") && localName k)
    let (v,rest) ← initialValue ts
    let (later,tail) ← declarations fuel rest
    guard ((lookup k later).isNone)
    return ((k,v)::later,tail)
  | _,_ => none

def throws : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "RangeError" :: .comma ::
    .lp :: .rp :: .word "=>" :: ts => some ts
  | _ => none

def invalidDate : Tokens → Option Tokens
  | .word "const" :: .word ident :: .gt :: .word "new" :: .word "Date" :: .lp ::
     .word "NaN" :: .rp :: .semi :: ts => do
    let .word x :: .dot :: .word "toTemporalInstant" :: .lp :: .rp :: .rp ::
      .semi :: .rc :: .lc :: rest ← throws ts | none
    guard (localName ident && x == ident)
    return rest
  | _ => none

end JsProof.Test262.DateInstantEdge
