import Test262IteratorProposalValidationRun

/-! A closed object literal and a sequence of error assertions with
optional resets. Bind each getter, return body and subsequent assertion
to the declared local. Do not substitute another variable's result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalValidation
open BoundInvocation (Input Reader distinct)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Objects.Iteration.Proposal (Fault)

abbrev lexAll := BoundInvocation.lexAll

def numeric (negative : Bool) : Reader Argument
  | .number n :: t => some (.constant (.whole negative n),t)
  | .tenths n d :: t => some (.constant (.tenth negative n d),t)
  | .word "Infinity" :: t => some (.constant (.infinity negative),t)
  | .word "NaN" :: t => some (.constant .nan,t)
  | _ => none

def expression : Reader Argument
  | .word "undefined" :: t => some (.constant .undef,t)
  | .word "null" :: t => some (.constant .null,t)
  | .word "true" :: t => some (.constant (.flag true),t)
  | .word "false" :: t => some (.constant (.flag false),t)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .plus :: .number n :: t =>
    some (.maximumPlus n,t)
  | .str s :: t => some (.constant (.text s),t)
  | .minus :: t => numeric true t
  | t => numeric false t

def args : Reader (Argument × Argument) := fun ts => do
  if let .rp :: t := ts then return ((.constant .undef,.constant .undef),t)
  let (a,t) ← expression ts
  if let .rp :: t := t then return ((a,.constant .undef),t)
  let (b,.rp :: t) ← expression (← consume [.comma] t) | none
  return ((a,b),t)

def fault : String → Option Fault
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | _ => none

def objectEnd : Input → Option Input
  | .comma :: .rc :: .semi :: t | .rc :: .semi :: t => some t
  | _ => none

def poisonBody (ts : Input) : Option Input := do
  let .str _ :: .rp :: .semi :: .rc :: t ← consume [.word "throw",.word "new",
    .word "Test262Error",.lp] ts | none
  return t

def sourceLiteral (kind : Hook) (counter : String) (ts : Input) : Option Input := do
  let t ← consume [.lc,.word "__proto__",.colon,.word "Iterator",.dot,.word "prototype",
    .comma,.word "get",.word "next",.lp,.rp,.lc] ts
  let .comma :: t ← poisonBody t | none
  match kind with
  | .method =>
    objectEnd (← consume [.word "return",.lp,.rp,.lc,.word counter,.eq,.word "true",.semi,
      .word "return",.lc,.rc,.semi,.rc] t)
  | .getter =>
    let t ← consume [.word "get",.word "return",.lp,.rp,.lc,.increment,.word counter,.semi] t
    objectEnd (← poisonBody t)

def observe (kind : Hook) : Reader Values.Datum := fun ts => do
  match kind,ts with
  | .method,.word "true" :: t => return (.flag true,t)
  | .method,.word "false" :: t => return (.flag false,t)
  | .getter,.number n :: t => return (.number (.ofNat n),t)
  | _,_ => none

def readTrial (kind : Hook) (counter it : String) : Reader Trial := fun ts => do
  let reset := consume [.word counter,.eq,.word "false",.semi] ts
  if let .getter := kind then guard reset.isNone
  let .word err :: t ← consume [.word "assert",.dot,.word "throws",.lp] (reset.getD ts) | none
  let .word method :: .lp :: t ← consume [.comma,.word "function",.lp,.rp,.lc,
    .word it,.dot] t | none
  let ((a,b),t) ← args t
  let t ← finish (← consume [.semi,.rc] t)
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word counter,.comma] t
  let (d,t) ← observe kind t
  return (⟨reset.isSome,← IteratorProposal.ofName method,a,b,← fault err,d⟩,← finish t)

def trials (kind : Hook) (counter it : String) : Nat → Input → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (c,t) ← readTrial kind counter it t
    return c :: (← trials kind counter it k t)

def decode (ts : Input) : Option Program := do
  let .word "let" :: .word counter :: .eq :: init :: .semi :: .word "let" ::
    .word it :: .eq :: ts := ts | none
  guard (distinct [counter,it])
  let kind : Hook ← match init with
    | .word "false" => some .method
    | .number 0 => some .getter
    | _ => none
  let ts ← sourceLiteral kind counter ts
  let first :: rest ← trials kind counter it 12 ts | none
  return ⟨kind,first::rest⟩

-- The only ++ token is a prefix operation directly inside a block.
-- Its preceding line boundary is unrestricted.
def lines : Tokens → Bool
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _
  | ⟨.word "return",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: t => lines t
  | [] => true

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalValidation
