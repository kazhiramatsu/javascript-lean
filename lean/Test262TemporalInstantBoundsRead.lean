import Test262TemporalInstantBoundsEquals

/-!
Both out-of-range arrows and both endpoint calls must use the same entry and global variable. Read the two ISO arguments independently and reject any trailing source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)
open TemporalBuiltin (ValueSlot)
open TemporalInstantInput (Realm Live)
variable {S : Type} {r : Realm} {w t z : World S} {fn i j k : ObjectId} {n m : Int}

open TemporalLex (Reader take word arrow string)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInstantInput.lexAll

def calls : Entry → List Runtime.Lexeme
  | .ctor => [.word "new",.word "Temporal",.dot,.word "Instant",.lp]
  | .nanos => [.word "Temporal",.dot,.word "Instant",.dot,.word "fromEpochNanoseconds",.lp]
  | .millis => [.word "Temporal",.dot,.word "Instant",.dot,.word "fromEpochMilliseconds",.lp]

def bound : Reader (Bool × Nat)
  | ⟨.big n,_⟩::t => some ((true,n),t)
  | ⟨.js (.number n),_⟩::t => some ((false,n),t)
  | _ => none

def subject (s : Side) : List Runtime.Lexeme :=
  match s with
  | .lower => [.minus,.word "limit"]
  | .upper => [.word "limit"]

def neighbor (e : Entry) (s : Side) (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] ts)
  let t ← take (calls e ++ subject s) t
  let ((big,n),t) ← bound (← take [match s with | .lower => .minus | .upper => .plus] t)
  guard (n = 1 ∧ big = decide (e ≠ .millis))
  take [.rp,.rp,.semi] t

def compareSide (e : Entry) (s : Side) : Reader Text := fun ts => do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertInstantsEqual",.lp] ts
  let t ← take (calls e ++ subject s) t
  let (text,t) ← string (← take [.rp,.comma,.word "Temporal",.dot,.word "Instant",.dot,
    .word "from",.lp] t)
  return (text,← take [.rp,.rp,.semi] t)

def read (e : Entry) (n : Nat) (ts : Tokens) : Option Program := do
  let t ← neighbor e .lower ts
  let t ← neighbor e .upper t
  let (lo,t) ← compareSide e .lower t
  let (hi,[]) ← compareSide e .upper t | none
  return ⟨e,n,lo,hi⟩

def parse (ts : Tokens) : Option Program := do
  let ((big,n),t) ← bound (← take [.word "var",.word "limit",.eq] ts)
  let t ← take [.semi] t
  if big then read .ctor n t <|> read .nanos n t else read .millis n t

end JsProof.Test262.TemporalInstantBounds
