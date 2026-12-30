import Test262TemporalJsonRenderSeries

/-!
Scan division independently from both kinds of comment. Capture the
BigInt constant from the helper body and the signed year at every
call. Enforce the no-line-terminator restriction after return.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

abbrev Tokens := TemporalLex.Tokens

def part (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/', '/'::_ | '/', '*'::_ => Runtime.Lex.read false line c cs
  | '/', '='::_ => none
  | '/', _ => some (.symbol (.word "/"),cs)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← part line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal token"

def sameLine : Tokens → Option Tokens
  | asList@(⟨_,false⟩::_) => some asList
  | _ => none

def template (ts : Tokens) : Option (Int × Tokens) := do
  let t ← take [.word "function",.word "epochNsInYear",.lp,.word "year",.rp,.lc,
    .word "const",.word "avgNsPerYear",.eq] ts
  let (.big avg,t) ← TemporalConstruct.literal t | none
  let t ← sameLine (← take [.semi,.word "return"] t)
  let (.big 1970,t) ← TemporalConstruct.literal (← take [.lp,.word "year",.minus] t) | none
  let t ← take [.rp,.star,.word "avgNsPerYear",.plus,.lp,.word "avgNsPerYear",.word "/"] t
  let (.big 2,t) ← TemporalConstruct.literal t | none
  return (avg,← take [.rp,.semi,.rc] t)

def source (avg : Option Int) (ts : Tokens) : Option (Source × Tokens) := do
  let some a := avg | do
    let (arg,t) ← TemporalConstruct.construct ts
    return (.direct arg,t)
  let (f,t) ← TemporalLex.family (← take [.word "new"] ts)
  let t ← take [.lp,.word "epochNsInYear",.lp] t
  let (.big year,t) ← TemporalConstruct.literal t | none
  let t ← take [.rp] t
  if f = .instant then return (.epoch false year a,← take [.rp] t)
  guard (f = .zonedDateTime)
  let (s,t) ← string (← take [.comma] t)
  guard (s = ascii "UTC")
  return (.epoch true year a,← take [.rp] t)

def line (avg : Option Int) : Reader (Family × Method × Row) := fun ts => do
  let (src,t) ← source avg (← take [.word "instance",.eq] ts)
  let (method,t) ← word (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "instance",.dot] t)
  let m ← match method with
    | "toJSON" => some Method.json
    | "toString" => some .display
    | _ => none
  let (s,t) ← string (← take [.lp,.rp,.comma] t)
  return ((src.args.family,m,⟨src,s⟩),← endTest t)

def lines (avg : Option Int) (f : Family) (m : Method) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ((g,other,x),t) ← line avg ts
    guard (g = f ∧ other = m)
    return x::(← lines avg f m fuel t)

def binding (ts : Tokens) : Option Program := do
  let (avg,t) := match template ts with
    | none => (none,ts)
    | some (a,t) => (some a,t)
  let ((f,m,x),t) ← line avg (← take [.word "let"] t)
  return ⟨f,m,false,x::(← lines avg f m 64 t)⟩

end JsProof.Test262.TemporalJsonRender
