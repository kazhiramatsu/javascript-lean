import Test262TemporalLimits

/-!
Nested offset loops. The declaration arrays are evaluated in source
order before the offset literal. The outer iteration binds offset
and the inner one binds arg. No description variable is in scope.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalWall
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open TemporalOffset (Step Available ArrayLiteral Walk)
open TemporalLimits (Body Group)

abbrev Tokens := TemporalLex.Tokens

def label : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (3,cs)
  | '$'::'{'::'a'::'r'::'g'::'}'::cs => label cs
  | '$'::'{'::'o'::'f'::'f'::'s'::'e'::'t'::'}'::cs => label cs
  | c::cs => if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then label cs else none

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith label (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported offset option token"

structure Block where
  strings : List Text
  succeeds : Bool
  deriving Repr, Lean.ToExpr

structure Phase where
  blocks : List Block
  modes : List Text
  deriving Repr, Lean.ToExpr

abbrev Program := List Phase

def site : Site := ⟨.zonedDateTime,.fromString⟩

namespace Read
open TemporalLex (take Reader family)
open TemporalInvalid.Read (beginAssert endAssert)
open TemporalOffset.Read (array loop)

def call (ts : Tokens) : Option Tokens := do
  let (f,t) ← family ts
  guard (f = .zonedDateTime)
  take [.dot,.word "from",.lp,.word "arg",.comma,.lc,.word "offset",.rc,.rp] t

def inner (name : String) (success : Bool) (ts : Tokens) : Option Tokens := do
  let t ← loop name ts
  if success then return ← take [.semi,.rc] (← call t)
  let (block,t) ← beginAssert t
  take [.rc] (← endAssert block 3 (← call t))

def outer (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← take [.word "for",.lp,.word "const",.word "offset",.word "of",.lb] ts
  let (ms,t) ← TemporalInvalid.offsets 16 t
  return (ms,← take [.rp,.lc] t)

def one (name : String) (success : Bool) (ts : Tokens) : Option (Phase × Tokens) := do
  let (xs,t) ← array name ts
  let (ms,t) ← outer t
  return (⟨[⟨xs,success⟩],ms⟩,← take [.rc] (← inner name success t))

def middle (ts : Tokens) : Option (Phase × Tokens) := do
  let yes := "validStringsForOffsetPreferReject"
  let no := "invalidStringsForOffsetPreferReject"
  let (xs,t) ← array yes ts
  let (ys,t) ← array no t
  let (ms,t) ← outer t
  let t ← inner yes true t
  let t ← inner no false t
  return (⟨[⟨xs,true⟩,⟨ys,false⟩],ms⟩,← take [.rc] t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← Read.one "validStringsForOffsetUseIgnore" true ts
  let (second,t) ← Read.middle t
  let (third,[]) ← Read.one "invalidStrings" false t | none
  return [first,second,third]

def Block.ok (m : Text) (b : Block) :=
  TemporalLimits.group site none b.strings b.succeeds [.offset m]

def sections (bs : List Block) (m : Text) := bs.all (Block.ok m)

def Phase.valid (p : Phase) :=
  decide (p.modes.length ≤ Arrays.maxLength) && !p.modes.isEmpty && !p.blocks.isEmpty &&
  p.blocks.all (fun b => decide (b.strings.length ≤ Arrays.maxLength)) &&
  p.modes.all (sections p.blocks)

def check (p : Program) := !p.isEmpty && p.all Phase.valid

end JsProof.Test262.TemporalWall
