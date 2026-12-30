import Test262RegExpIndexCounterRun
import Test262RegExpIndexCounterScan

/-! Repeated assignments of ordinary index objects with one or two
distinct conversion hooks. The anonymous bodies update the captured
counter and return a primitive or fall through. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)
open RegExpArrayMessage (Message)
open RegExpStrictReset (safe)
abbrev lexAll := RegExpIndexCounterScan.lexAll

def literal (r : String) : Option RegExpSyntax.Literal := do
  let ['/',c,'/'] := bytes r | none
  guard (c = '.' ∨ 'a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z' ∨ '0' ≤ c ∧ c ≤ '9')
  RegExpSyntax.literal r

def binding : Reader (String × String × RegExpSyntax.Literal × Nat)
  | .word "var" :: .word r :: .gt :: .word rx :: .comma :: .word name :: .gt ::
    .decimal n :: .semi :: ts => do
    guard (safe [] r && safe [r] name && decide (n ≤ 9007199254740991))
    return ((r,name,← literal rx,n),ts)
  | _ => none

def result : Reader Datum
  | .rc :: ts => some (.undef,ts)
  | .word "return" :: .decimal n :: .semi :: .rc :: ts => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),ts)
  | .word "return" :: .text s :: .semi :: .rc :: ts => do
    guard (Strings.allowed s)
    return (.text s,ts)
  | _ => none

def field (name : String) : Reader Field
  | .word k :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .word counter ::
    token :: .semi :: ts => do
    guard (counter = name)
    let hook ← match k with
      | "valueOf" => some Hook.valueOf
      | "toString" => some Hook.toString
      | _ => none
    let direction ← match token with
      | .question => some Update.Direction.inc
      | .word "--" => some Update.Direction.dec
      | _ => none
    let (d,tail) ← result ts
    return (⟨hook,⟨direction,d⟩⟩,tail)
  | _ => none

def fields (name : String) (ts : Tokens) : Option (List Field × Tokens) := do
  let (a,tail) ← field name ts
  match tail with
  | .comma :: more =>
    let (b,tail) ← field name more
    guard (a.name ≠ b.name)
    return ([a,b],tail)
  | _ => return ([a],tail)

def instruction (r name : String) : Reader Instruction
  | .word id :: .dot :: .word "lastIndex" :: .gt :: .lc :: ts => do
    let (fs,.rc :: .semi :: .word x :: .dot :: .word "exec" :: .lp :: .text s :: .rp ::
        .semi :: tail) ← fields name ts | none
    guard (r = id ∧ r = x)
    return (⟨fs,s⟩,tail)
  | _ => none

def suffixArg (name : String) : Tokens → Option Message
  | [.rp,.semi] => some .missing
  | [.comma,.text msg,.rp,.semi] => some (.fixed msg)
  | [.comma,.text msg,.sign false,.word counter,.rp,.semi] => do
    guard (counter = name)
    return (.indexed msg)
  | _ => none

def finish (name : String) : Tokens → Option (Nat × Message)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word counter :: .comma ::
    .decimal n :: tail => do
    guard (counter = name ∧ n ≤ 9007199254740991)
    return (n,← suffixArg name tail)
  | _ => none

def sequenceOf (r name : String) :
    Nat → Tokens → Option (List Instruction × Nat × Message)
  | 0,_ => none
  | n+1,ts => do
    let (i,tail) ← instruction r name ts
    if let some (k,m) := finish name tail then return ([i],k,m)
    let (is,k,m) ← sequenceOf r name n tail
    return (i::is,k,m)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpIndexCounterScan.permitted ts)
  let ((r,name,rx,n),tail) ← binding (ts.map Lex.Token.kind)
  let (rows,k,m) ← sequenceOf r name 8 tail
  return ⟨rx,name,n,rows,k,m⟩

end JsProof.Test262.RegExpIndexCounter
