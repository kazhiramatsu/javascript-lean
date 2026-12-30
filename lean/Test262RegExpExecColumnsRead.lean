import Test262RegExpExecColumnsRows

/-! The direct declarations have fresh identifiers. Every reference
to a previously bound regex, result or subject is checked. An extra
statement after any supported group remains visible to the parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecColumns
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpExecSlice (LocalResult bound)
open RegExpTextScan (Tokens Reader)
open RegExpBorrowedText.Parser (start assertion clean close)

abbrev lexAll := RegExpTextScan.lexAll

def member (name : String) (i : Nat) : Reader Text := fun ts => do
  let .basic (.word n) :: .basic .lb :: .basic (.decimal k) :: .basic .rb ::
      .basic .comma :: .basic (.text expected) :: t ← assertion "sameValue" ts | none
  guard (n = name ∧ k = i)
  guard (Strings.allowed expected)
  return (expected,← close t)

def position (name : String) : Reader Nat := fun ts => do
  let .basic (.word n) :: .basic .dot :: .basic (.word "index") :: .basic .comma ::
      .basic (.decimal k) :: t ← assertion "sameValue" ts | none
  guard (n = name ∧ k ≤ 9007199254740991)
  return (k,← close t)

def captureBlock (f : Header) (rx : String) (r : Literal) : Reader Captures
  | .basic (.word "const") :: .basic (.word x) :: .basic .gt ::
      .basic (.word callee) :: .basic .dot :: .basic (.word "exec") :: .basic .lp ::
      .basic (.word arg) :: .basic .rp :: .basic .semi :: t => do
    guard (callee = rx ∧ arg = f.textName)
    guard (compile true r).isSome
    let (a,t) ← member x 1 t
    let (b,t) ← member x 2 t
    let (n,t) ← position x t
    return (⟨rx,x,r,a,b,n⟩,t)
  | _ => none

def ordinary (name : String) : Reader Observation := fun ts => do
  let .literal raw flags :: .basic .dot :: .basic (.word "exec") :: .basic .lp ::
      .basic (.word arg) :: .basic .rp :: .basic .comma :: .basic .lb ::
      .basic (.text expected) :: .basic .rb :: t ← assertion "compareArray" ts | none
  let re : Literal := ⟨raw,flags⟩
  guard (arg = name)
  guard ((compile false re).isSome && Strings.allowed expected)
  return (⟨re,expected⟩,← close t)

def lines (f : Header) (label : String) :
    Nat → List String → Tokens → Option (List Line)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.basic (.word "const") :: .basic (.word rx) :: .basic .gt ::
      .literal raw flags :: .basic .semi :: t => do
    let (c,t) ← captureBlock f rx ⟨raw,flags⟩ t
    let next := rx :: c.answer :: env
    guard (clean next)
    return .fields c :: (← lines f label n next t)
  | n+1,env,.basic (.word "const") :: .basic (.word name) :: .basic .gt ::
      .basic (.text s) :: .basic .semi :: t => do
    guard (clean (name :: env))
    let (a,t) ← ordinary name t
    let (b,t) ← ordinary name t
    return .constant name s a b :: (← lines f label n (name :: env) t)
  | n+1,env,t => do
    let (r,rest) ← RegExpExecSlice.row f label t
    return .invoke r :: (← lines f label n env rest)

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← start ts
  guard f.extra.isNone
  let (label,t) ← RegExpExecSlice.result f t
  let rest ← RegExpExecSlice.projectRead label t
  let rs ← lines f label rest.length (label :: f.names) rest
  guard (!rs.isEmpty)
  return ⟨f,rs⟩

end JsProof.Test262.RegExpExecColumns
