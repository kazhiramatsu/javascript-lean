import Test262DateInstantEdgeRead

/-! Full consumption of both assertion groups. No alias, computed
argument, unobserved callback body or alternate zone is inferred. -/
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

def method : String → Option Bool
  | "add" => some false
  | "subtract" => some true
  | _ => none

def delta : Tokens → Option (Int × Tokens)
  | .sign neg :: .bigint n :: ts => some (if neg then -n else n,ts)
  | ts => some (0,ts)

def same : Tokens → Option (Op × Tokens)
  | .word x :: .dot :: .word "epochNanoseconds" :: .comma ::
    .word y :: .dot :: .word "epochNanoseconds" :: .rp :: .semi :: ts =>
    some (.epoch x y,ts)
  | .word x :: .dot :: .word "toZonedDateTimeISO" :: .lp :: .text a :: .rp ::
      .dot :: .word "toString" :: .lp :: .rp :: .comma ::
    .word y :: .dot :: .word "toZonedDateTimeISO" :: .lp :: .text b :: .rp ::
      .dot :: .word "toString" :: .lp :: .rp :: .rp :: .semi :: ts => do
    guard (a == [85,84,67] && b == a)
    return (.zoned x y,ts)
  | .word x :: .dot :: .word op :: .lp :: .word y :: .rp :: .dot ::
    .word "epochNanoseconds" :: .comma :: .word k :: .dot :: .word "epochNanoseconds" :: ts => do
    let sub ← method op
    let (d,.rp :: .semi :: rest) ← delta ts | none
    return (.shift x sub y (some (k,d)),rest)
  | _ => none

def statement : Tokens → Option (Op × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | ts => do
    let .word x :: .dot :: .word op :: .lp :: .word y :: .rp :: .rp :: .semi :: rest
      ← throws ts | none
    let sub ← method op
    return (.shift x sub y none,rest)

def block : Nat → Tokens → Option (List Op × Tokens)
  | _,.rc :: ts => some ([],ts)
  | fuel+1,ts => do
    let (o,rest) ← statement ts
    let (tail,last) ← block fuel rest
    return (o::tail,last)
  | _,_ => none

structure Program where
  decls : Decls
  first : List Op
  second : List Op
  deriving Lean.ToExpr

def parse (ts : Lex.Tokens) : Option Program := do
  guard (noBreak ts)
  let (ds,rest) ← declarations 32 (kinds false ts)
  let rest ← invalidDate rest
  let (first,.lc :: rest) ← block 48 rest | none
  let (second,[]) ← block 48 rest | none
  guard (!ds.isEmpty && !first.isEmpty && !second.isEmpty)
  return ⟨ds,first,second⟩

end JsProof.Test262.DateInstantEdge
