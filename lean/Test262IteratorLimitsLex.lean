import Test262IteratorLimitsRun

/-! The extra BigInt token is a contiguous 0n only. A gap, a
comment or an identifier suffix cannot be swallowed. Other tokens
and their line boundaries use the common Script lexer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLimits
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '0','n'::tail => do
    guard (!(tail.head?.any idPart))
    return (.symbol (.word "0n"),tail)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    let rest ← scan n p.after t
    return p.emit line rest

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported count argument token"
  return ts

theorem bigint_boundary (line : Bool) (c : Char) (tail : List Char)
    (part : idPart c = true) : piece line '0' ('n'::c::tail) = none := by
  change (do
    guard (!idPart c)
    some (Runtime.Lex.Part.symbol (.word "0n"),c::tail)) = none
  rw [part]
  rfl

def numeric (neg : Bool) : Reader Argument
  | .number n::ts => some (.literal (.whole neg n),ts)
  | .tenths n d::ts => do
    guard (d < 10)
    return (.literal (.tenth neg n d),ts)
  | .word "Infinity"::ts => some (.literal (.infinity neg),ts)
  | .word "NaN"::ts => some (.literal .nan,ts)
  | _ => none

def value (hook : Option String) : Reader Argument
  | .minus :: ts => numeric true ts
  | .word "0n" :: ts => some (.bigZero,ts)
  | .word "Symbol" :: .lp :: .str x :: .rp :: ts => some (.symbol (some x),ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol none,ts)
  | t => do
    if let .word x :: ts := t then
      if hook == some x then return (.hook,ts)
    numeric false t

def want : String → Option Want
  | "RangeError" => some .rangeError
  | "TypeError" => some .typeError
  | _ => none

def statement (hook : Option String) (fn : String) (ts : Input) : Option (Trial × Input) := do
  if let some (.word err :: t) := consume [.word "assert",.dot,.word "throws",.lp] ts then
    let (x,.rp :: t) ← value hook (← consume [.comma,.lp,.rp,.arrow,.word fn,.lp] t) | none
    return (⟨x,← want err⟩,← PrototypeGlobals.finish t)
  let (x,.rp :: .semi :: t) ← value hook (← consume [.word fn,.lp] ts) | none
  return (⟨x,.normal⟩,t)

end JsProof.Test262.IteratorLimits
