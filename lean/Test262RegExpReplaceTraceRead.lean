import Test262RegExpReplaceTraceSyntax

/-! The reset defaults are bound once. Each callback declaration is
paired with its call. A second declaration is rejected because function
hoisting could otherwise change the meaning of an earlier call. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace
open RegExpSplitTrace (spelling left resetTail logged same)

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
  global : Bool
  unicode : Bool

def definitions (items : Program) : Option (Defaults × Program) := do
  let .target x :: .global g :: .unicode u :: rest ←
    takeFixed headerLines (significant items) | none
  return (⟨x,g,u⟩,← takeFixed resetTail rest)

def pieces : Program → Option (Text × Program)
  | .part s true :: rest => do
    let (tail,t) ← pieces rest
    return (s ++ tail,t)
  | .part s false :: rest => some (s,rest)
  | _ => none

def replacementSite (first available : Bool) (items : Program) :
    Option (Replacer × Option Wanted × Program) := do
  if let .call declared (some template)::rest := items then
    guard (declared == first)
    return (.literal template,none,rest)
  guard available
  let fields ← takeFixed [definition,logged "call" "replaceFunc"] items
  let .arity n :: .arg 0 m :: .arg 1 x :: .arg 2 y :: .position pos :: tail := fields | none
  let .returns body :: rest ← takeFixed [same "args[4]" "target"] tail | none
  let .call declared none::remaining ← takeFixed ["}"] rest | none
  guard (declared == first)
  return (.function body,some ⟨n,m,x,y,pos⟩,remaining)

def row (d : Defaults) (first available : Bool) (items : Program) :
    Option (Command × Program) := do
  let .reset::start := items | none
  let (g,a) := match start with
    | .global g::rest => (g,rest)
    | _ => (d.global,start)
  let (u,b) := match a with
    | .unicode u::rest => (u,rest)
    | _ => (d.unicode,a)
  let (s,c) := match b with
    | .target s::rest => (s,rest)
    | _ => (d.target,b)
  let .responses xs :: .recorded values :: .writes ws :: site := c | none
  let (r,callback,.noSetter :: .output text :: .log :: tail) ←
    replacementSite first available site | none
  let (log,rest) ← pieces tail
  return (⟨⟨flags g u,s,values,xs,none⟩,r,callback,ws,text,log⟩,rest)

def loop (d : Defaults) : Nat → Bool → List Command → Program → Option (List Command)
  | 0,_,_,_ => none
  | _+1,_,rev,[.stop] => if rev.isEmpty then none else some rev.reverse
  | n+1,available,rev,xs => do
    let (c,rest) ← row d rev.isEmpty available xs
    loop d n (available && c.callback.isNone) (c::rev) rest

def produced (items : Program) := do
  let (defaults,rest) ← definitions items
  loop defaults 32 true [] rest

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

end JsProof.Test262.RegExpReplaceTrace
