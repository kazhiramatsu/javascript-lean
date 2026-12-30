import Test262DateISOEdgeObserve
import Test262StringLiteralScan
import Test262Decimal

/-! The two helper bodies and every invocation are read from the
entire Script. The binding introduced in a group is the only variable
allowed in its following one-to-four ISO observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateISOEdge
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open IntrinsicOwn (HasSlot)
set_option exponentiation.threshold 4096

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Group where
  stamp : Stamp
  expected : Option Number
  examples : List Example
  deriving Lean.ToExpr

structure Program where
  first : Group
  second : Option Group
  third : Option Group
  fourth : Option Group
  deriving Lean.ToExpr

def iso : Tokens → Option Tokens
  | .word "function" :: .word "iso" :: .lp :: .word "t" :: .rp :: .lc ::
    .word "return" :: .word "new" :: .word "Date" :: .lp :: .word "t" ::
    .rp :: .dot :: .word "toISOString" :: .lp :: .rp :: .semi :: .rc :: ts => some ts
  | _ => none

def signature : Tokens → Option Tokens
  | .word "function" :: .word "utc" :: .lp :: .word "year" :: .comma ::
    .word "month" :: .comma :: .word "day" :: .comma :: .word "hour" :: .comma ::
    .word "minute" :: .comma :: .word "second" :: .comma :: .word "millis" :: .rp ::
    .lc :: .word "var" :: .word "date" :: .gt :: .word "new" :: .word "Date" ::
    .lp :: .decimal 0 :: .rp :: .semi :: ts => some ts
  | _ => none

def calendar : Tokens → Option Tokens
  | .word "date" :: .dot :: .word "setUTCFullYear" :: .lp :: .word "year" :: .comma ::
    .word "month" :: .sign true :: .decimal 1 :: .comma :: .word "day" :: .rp ::
    .semi :: ts => some ts
  | _ => none

def time : Tokens → Option Tokens
  | .word "date" :: .dot :: .word "setUTCHours" :: .lp :: .word "hour" :: .comma ::
    .word "minute" :: .comma :: .word "second" :: .comma :: .word "millis" :: .rp ::
    .semi :: .word "return" :: .word "date" :: .dot :: .word "getTime" :: .lp ::
    .rp :: .semi :: .rc :: ts => some ts
  | _ => none

def year : Tokens → Option (Int × Tokens)
  | .decimal y :: ts => some (y,ts)
  | .sign neg :: .decimal y :: ts => some ((if neg then -(y : Int) else y),ts)
  | _ => none

def declaration : Tokens → Option (String × Stamp × Tokens)
  | .word "var" :: .word name :: .gt :: .word "utc" :: .lp :: ts => do
    guard (name == "maxDateSimple" || name == "minDateSimple" ||
      name == "maxDateExtended" || name == "minDateExtended")
    let (y,.comma :: .decimal m :: .comma :: .decimal d :: .comma :: .decimal hour ::
      .comma :: .decimal minute :: .comma :: .decimal second :: .comma ::
      .decimal milli :: .rp :: .semi :: rest) ← year ts | none
    guard (y.natAbs ≤ 280000 && m ≤ 240 && d ≤ 10000 && hour ≤ 24 && minute ≤ 60 &&
      second ≤ 60 && milli ≤ 1000)
    return (name,⟨y,m,d,hour,minute,second,milli⟩,rest)
  | _ => none

def compare (name : String) : Tokens → Option (Option Number × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .comma ::
    .sign neg :: .fraction n exp :: .rp :: .semi :: ts => do
    guard (id == name)
    return (some (← Decimal.ofParts neg n exp),ts)
  | ts => some (none,ts)

def expression (name : String) : Tokens → Option (Int × Tokens)
  | .word "iso" :: .lp :: .word id :: .rp :: ts => do
    guard (id == name)
    return (0,ts)
  | .word "iso" :: .lp :: .word id :: .sign neg :: .decimal 1 :: .rp :: ts => do
    guard (id == name)
    return ((if neg then -1 else 1),ts)
  | _ => none

def assertion (name : String) : Tokens → Option (Example × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (shift,.comma :: .text value :: .rp :: .semi :: tail) ← expression name ts | none
    return (⟨shift,.normal value⟩,tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
    .lp :: .rp :: .word "=>" :: ts => do
    guard (err == "TypeError" || err == "RangeError")
    let (shift,.rp :: .semi :: tail) ← expression name ts | none
    return (⟨shift,if err == "RangeError" then .rangeError else .typeError⟩,tail)
  | _ => none

def examples (name : String) : Nat → Tokens → Option (List Example × Tokens)
  | 0,_ => none
  | k+1,ts => do
    let (x,t) ← assertion name ts
    match t with
    | .word "assert" :: _ =>
      let (xs,last) ← examples name k t
      return (x::xs,last)
    | _ => return ([x],t)

def group (ts : Tokens) : Option (Group × Tokens) := do
  let (name,stamp,t) ← declaration ts
  let (expected,u) ← compare name t
  let (xs,last) ← examples name 4 u
  return (⟨stamp,expected,xs⟩,last)

def optionalGroup : Tokens → Option (Option Group × Tokens)
  | [] => some (none,[])
  | ts => do
    let (g,t) ← group ts
    return (some g,t)

def parse (ts : Lex.Tokens) : Option Program := do
  let rest ← time (← calendar (← signature (← iso (ts.map Lex.Token.kind))))
  let (a,first) ← group rest
  let (b,second) ← optionalGroup first
  let (c,third) ← optionalGroup second
  let (d,[]) ← optionalGroup third | none
  return ⟨a,b,c,d⟩

end JsProof.Test262.DateISOEdge
