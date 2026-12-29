import Test262TemporalDurationLimitRun
import Test262IteratorFragments

/-!
Read complete productions on either side of every newline cut. Row
terminators belong to the row. Every message interpolates only the
primitive description obtained by the same destructuring operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

open TemporalConstruct (Input)
open TemporalLex (take arrow string word Reader Tokens)
open TemporalInfinity (mark)
open TemporalInfinity.Parser (binder)

inductive End where
  | fromString
  | compare
  | arithmetic (subtract : Bool)
  deriving Lean.ToExpr

inductive Piece where
  | start (receiver : Option Input)
  | row (data : Row)
  | finish (action : End)
  deriving Lean.ToExpr

namespace Read

def start (ts : Tokens) : Option Piece := do
  let entry := binder "instance" ts
  let (receiver,t) := match entry with
    | none => (none,ts)
    | some (b,t) => (some b.input,t)
  let [] ← take [.word "const",.word "cases",.eq,.lb] t | none
  return .start receiver

def source : Reader Source := fun ts => do
  if let some (s,t) := string ts then return (.text s,t)
  let (xs,t) ← TemporalDurationReject.Read.fields 12 [] (← take [.lc] ts)
  return (.bag xs,t)

def row (ts : Tokens) : Option Piece := do
  let (x,t) ← source (← take [.lb] ts)
  let (desc,t) ← string (← take [.comma] t)
  let [] ← take [.rb,.comma] t | none
  return .row ⟨x,desc⟩

def beginAssert (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  arrow t

def finishAssert (suffix : String) :=
  take [.rp,.comma,.word (mark ("${descr} is out of range" ++ suffix)),.rp,.semi]

def compare (first : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp] ts
  let t ← if first then take [.word "arg",.comma] t else some t
  let t ← take [.word "new",.word "Temporal",.dot,.word "Duration",.lp,.rp] t
  if first then finishAssert " (first argument)" t
  else finishAssert " (second argument)" (← take [.comma,.word "arg"] t)

def finish (ts : Tokens) : Option Piece := do
  let t ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "arg",.comma,
    .word "descr",.rb,.word "of",.word "cases",.rp,.lc] ts
  let t ← beginAssert t
  if let some t := compare true t then
    let [.mk (.js .rc) _] ← compare false (← beginAssert t) | none
    return .finish .compare
  let (op,t) ← if let some t := take [.word "Temporal",.dot,.word "Duration",.dot,.word "from"] t
    then some (End.fromString,t)
    else do
      let (method,t) ← word (← take [.word "instance",.dot] t)
      guard (method = "add" ∨ method = "subtract")
      pure (End.arithmetic (method == "subtract"),t)
  let [.mk (.js .rc) _] ← finishAssert "" (← take [.lp,.word "arg"] t) | none
  return .finish op

end Read

/-- 2^53 itself is exact although it is one past the largest safe integer.
Reject larger integral literals. Long decimal strings take a separate
path through the binary64 conversion in DurationLiteral.integer. -/
def numeral (n : Nat) : List Char → Option (Nat × List Char)
  | [] => some (n,[])
  | c::cs => do
    if digit c then
      let m := 10*n + (c.toNat-48)
      guard (n > 0 ∧ m ≤ 2^53)
      numeral m cs
    else
      guard (!idPart c && c != '.')
      return (n,c::cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (s,t) ← TemporalInfinity.template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if digit c then
      if let some (n,t) := TemporalInvalid.big c cs then
        return ⟨.big n,line⟩ :: (← scan fuel false t)
      let (n,t) ← numeral (c.toNat-48) cs
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def tokens (s : String) := scan (s.utf8ByteSize + 1) false (bytes s)

def read (text : String) : Option Piece := do
  let ts ← tokens text
  match ts with
  | ⟨.js .lb,_⟩::_ => Read.row ts
  | ⟨.js .rb,_⟩::_ => Read.finish ts
  | _ => Read.start ts

def chunks (body : String) : Option (Array (String × Piece)) := do
  let mut pieces := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.trimAsciiEnd.endsWith "[" && !line.trimAsciiEnd.endsWith "]," then continue
    let fragment := String.intercalate "\n" pending.reverse
    let some p := read fragment | continue
    pieces := pieces.push (fragment,p)
    pending := []
  let rest := String.intercalate "\n" pending.reverse
  return pieces.push (rest, ← read rest)

def resolve : Option Input → End → Option Use
  | none, .fromString => some .fromString
  | none, .compare => some .compare
  | some x, .arithmetic sub => some (.arithmetic x sub)
  | _,_ => none

def rows (x : Option Input) (rev : List Row) : List Piece → Option Program
  | [.finish action] => do return ⟨← resolve x action,rev.reverse⟩
  | .row a::t => rows x (a::rev) t
  | _ => none

def assemble : List Piece → Option Program
  | .start x::t => rows x [] t
  | _ => none

end JsProof.Test262.TemporalDurationLimit
