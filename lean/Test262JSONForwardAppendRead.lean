import Test262JSONForwardAppendLex

/-! Each accepted block declares a fresh private trace and parse result.
The callback can only log, add a text datum through its holder, and
return a fresh read. The comparator occurs after JSON.parse. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONForwardAppend
open BoundInvocation (Reader Input)
open GeneratorMeta (ascii)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Objects (Key)
open Values (Text)

def layout (k v : String) : Reader Layout
  | .word "#trace" :: .str a :: .word key :: .str b :: .word value :: .str c ::
      .word "source" :: .str d :: rest => do
    guard (key = k && value = v)
    return (⟨a,b,c,d⟩,rest)
  | _ => none

def update : Reader (Option Key × Text)
  | .dot :: .word "push" :: .lp :: .str text :: .rp :: .semi :: rest =>
    some ((none,text),rest)
  | ts => do
    let (k,.eq :: .str text :: .semi :: rest) ← JSONMember.field ts | none
    guard (k != .string (ascii "__proto__"))
    return ((some k,text),rest)

def query (ts : Input) : Option (Query × Input) := do
  let .lc :: .word "let" :: .word log :: ts := ts | none
  let .word result :: ts ← consume [.eq,.lb,.rb,.semi,.word "const"] ts | none
  let .str source :: .comma :: .word "function" :: ts ← consume
    [.eq,.word "JSON",.dot,.word "parse",.lp] ts | none
  let (names,ts) := match ts with
    | .word f :: rest => ([f],rest)
    | rest => ([],rest)
  let .lp :: .word key :: .comma :: .word value :: ts := ts | none
  guard (BoundInvocation.distinct (log::result::key::value::"source"::names))
  let ts ← consume [.comma,.lc,.word "source",.rc,.rp,.lc,.word log,.dot,.word "push",.lp] ts
  let (template,ts) ← layout key value ts
  let .number n :: .rp :: .lc :: .word "this" :: ts ←
    consume [.rp,.semi,.word "if",.lp,.word value,.same] ts | none
  let (target,ts) ← JSONMember.field ts
  guard (target != .string (ascii "__proto__"))
  let ((k,x),ts) ← update ts
  let ts ← consume [.rc,.word "return",.word "this",.lb,.word key,.rb,.semi,.rc,.rp,.semi] ts
  let ts ← consume [.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] ts
  let (expected,ts) ← JSONReviver.names 1025 ts
  let .rc :: rest ← finish ts | none
  return (⟨source,template,n,target,k,x,expected⟩,rest)

def blocks : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (q,rest) ← query ts
    return q :: (← blocks n rest)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let p ← blocks 33 (← JSONSourceLex.input tokens)
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONForwardAppend
