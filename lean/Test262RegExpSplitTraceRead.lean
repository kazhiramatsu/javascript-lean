import Test262RegExpSplitTraceSyntax

/-! Bind the closed definitions, read the reset defaults once and demand
whole invocations with all three postconditions and final cleanup. A
missing or extra row, body edit, or truncated log cannot be ignored. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpSplitTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

def significant : Program → Program
  | [] => []
  | .trivia :: rest => significant rest
  | x::rest => x :: significant rest

def takeFixed : List String → Program → Option Program
  | [],rest => some rest
  | pattern::ps,.fixed s :: rest =>
    if spelling pattern (left (bytes s)) then takeFixed ps rest else none
  | _::_,_ => none

structure Defaults where
  target : Text
  flags : Text
  expected : Text

def definitions (items : Program) : Option (Defaults × Program) := do
  let .field .target x :: .field .flags f :: .field .expected e :: rest ←
    takeFixed headerLines (significant items) | none
  return (⟨x,f,e⟩,← takeFixed resetTail rest)

def pieces : Program → Option (Text × Program)
  | .part s true :: rest => do
    let (tail,t) ← pieces rest
    return (s ++ tail,t)
  | .part s false :: rest => some (s,rest)
  | _ => none

def row (d : Defaults) (first : Bool) (items : Program) : Option (Command × Program) := do
  let .reset::start := items | none
  let (flags,afterFlags) := match start with
    | .field .flags f::rest => (f,rest)
    | _ => (d.flags,start)
  let (wanted,afterWanted) := match afterFlags with
    | .field .expected f::rest => (f,rest)
    | _ => (d.expected,afterFlags)
  let (target,afterTarget) := match afterWanted with
    | .field .target x::rest => (x,rest)
    | _ => (d.target,afterWanted)
  let (shared,afterAlias) := match afterTarget with
    | .alias m::rest => (some m,rest)
    | _ => (none,afterTarget)
  let .execResults xs :: .recorded seq :: .writes ws :: .call declared ::
    .noSetter :: .json s :: .log :: tail := afterAlias | none
  guard (declared == first)
  let (log,rest) ← pieces tail
  return (⟨⟨flags,target,seq,xs,shared⟩,wanted,ws,s,log⟩,rest)

def loop (d : Defaults) : Nat → List Command → Program → Option (List Command)
  | 0,_,_ => none
  | _+1,rev,[.stop] => if rev.isEmpty then none else some rev.reverse
  | n+1,rev,xs => do
    let (c,rest) ← row d rev.isEmpty xs
    loop d n (c::rev) rest

def produced (items : Program) := do
  let (defaults,rest) ← definitions items
  loop defaults 32 [] rest

def check (items : Program) := (produced items).any all

structure Verified (items : Program) : Prop where
  before : (List.range 10).foldlM install emptyArray = some monitored
  calls : ∃ cs, produced items = some cs ∧ Executed cs
  after : (List.range 10).foldlM release monitored = some cleared
  lengthAfter : Arrays.lengthOf cleared = some (10,true)

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases hit : produced items with
  | none => rw [hit] at ok;cases ok
  | some cs =>
    rw [hit] at ok
    exact ⟨install_all,⟨cs,hit,executed ok⟩,release_all,remaining_length⟩

end JsProof.Test262.RegExpSplitTrace
