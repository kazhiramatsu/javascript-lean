import Test262TemporalConstructorInfinitySyntax

/-!
Each cut ends at a complete statement, a table boundary or a complete row. Reassembly checks the ordered direct calls, the opening declaration, all rows and exactly one loop.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)

namespace Read

def opening (ts : Tokens) : Option Piece := do
  let t ← arrow (← take [.word "const",.word "O",.eq,.lp,.word "primitiveValue",.comma,
    .word "propertyName",.rp] ts)
  let t ← arrow (← take [.lp,.word "calls",.rp] t)
  let [] ← take [.word "TemporalHelpers",.dot,.word "toPrimitiveObserver",.lp,
    .word "calls",.comma,.word "primitiveValue",.comma,.word "propertyName",.rp,.semi,
    .word "const",.word "tests",.eq,.lb] t | none
  return .opening

def row (ts : Tokens) : Option Piece := do
  let (desc,t) ← string (← take [.lb] ts)
  let (xs,t) ← args true 10 (← take [.comma,.lb] t)
  let (events,t) ← TemporalOptions.Read.strings 21 (← take [.comma,.lb] t)
  let [] ← take [.rb,.comma] t | none
  return .row ⟨desc,xs,events⟩

def loop (ts : Tokens) : Option Piece := do
  let t ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "description",.comma,
    .word "args",.comma,.word "expected",.rb,.word "of",.word "tests",.rp,.lc,
    .word "const",.word "actual",.eq,.lb,.rb,.semi,.word "const",.word "args_",.eq,
    .word "args",.dot,.word "map",.lp,.lp,.word "o",.rp] ts
  let (f,t) ← ctor (← take [.word "o",.lp,.word "actual",.rp,.rp,.semi] (← arrow t))
  let [] ← take [.word "#spread",.word "args_",.rp,.comma,.word "description",.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp,.word "actual",.comma,.word "expected",.comma,
    .word (mark "${description} order of operations"),.rp,.semi,.rc] t | none
  return .loop f

end Read

def read (s : String) : Option Piece := do
  let .ok ts := TemporalInfinity.lexAll s | none
  match ts with
  | ⟨.js (.word "assert"),_⟩::_ => Read.direct ts
  | ⟨.js (.word "const"),_⟩::_ => Read.opening ts
  | ⟨.js .lb,_⟩::_ => Read.row ts
  | ⟨.js .rb,_⟩::_ => Read.loop ts
  | _ => none

def chunks (body : String) : Option (Array (String × Piece)) := do
  let mut pieces := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    let text := line.trimAscii
    if !text.startsWith "assert.throws" && !text.startsWith "const tests" &&
        text != "],".toSlice then continue
    let fragment := String.intercalate "\n" pending.reverse
    let some p := read fragment | continue
    pieces := pieces.push (fragment,p)
    pending := []
  let rest := String.intercalate "\n" pending.reverse
  return pieces.push (rest,← read rest)

def rows (ds : List Direct) (rev : List Row) : List Piece → Option Program
  | [.loop f] => some ⟨ds,rev.reverse,f⟩
  | .row r::tail => rows ds (r::rev) tail
  | _ => none

def start (rev : List Direct) : List Piece → Option Program
  | .opening::tail => rows rev.reverse [] tail
  | .direct d::tail => start (d::rev) tail
  | _ => none

def assemble (items : List Piece) := start [] items

def parse (body : String) : Option Program := do
  assemble ((← chunks body).toList.map Prod.snd)

end JsProof.Test262.TemporalConstructorInfinity
