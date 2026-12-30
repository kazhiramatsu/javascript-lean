import Test262StringDefaultHintRead
import Test262StringDefaultHintSteps

/-! Declaration names are unique across the script and disjoint from
global variables. A function must be called exactly once, directly
following its declaration, with no intervening statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

def close (name : String) : List Item → Option (List Command × List Item)
  | .instruction c :: ts => do
    let (cs,rest) ← close name ts
    return (c::cs,rest)
  | .closing :: .apply fn :: tail => do
    guard (name = fn)
    return ([],tail)
  | _ => none

def compile : Nat → List Item → Option (List Block)
  | _,[] => some []
  | n+1,.instruction c :: ts => do
    return .global c :: (← compile n ts)
  | n+1,.function name :: .opening :: ts => do
    let (cs,tail) ← close name ts
    return .localCall name cs :: (← compile n tail)
  | _,_ => none

def functionNames : List Block → List String
  | [] => []
  | .global _ :: bs => functionNames bs
  | .localCall name _ :: bs => name :: functionNames bs

def unique : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

def valid (names : List String) : Block → Bool
  | .global (.construct x _) | .global (.data x _) => !names.contains x
  | _ => true

def assertion : Item → Bool
  | .instruction (.assert ..) => true
  | _ => false

def produced (items : Program) := do
  let xs := items.filter fun i => match i with | Item.trivia => false | _ => true
  let bs ← compile xs.length xs
  let fns := functionNames bs
  guard (items.any assertion && unique fns && bs.all (valid fns))
  return bs

def execute (items : Program) := (produced items).bind (run StringCreation.initial)

def check (items : Program) := (execute items).isSome

def Verified (items : Program) := ∃ bs t, produced items = some bs ∧
    Runs StringCreation.initial bs t

theorem verified (ok : check items = true) : Verified items := by
  cases eq : execute items with
  | none => rw [check,eq] at ok; cases ok
  | some t =>
    obtain ⟨bs,parsed,yes⟩ := Assign.bind_some_iff.mp eq
    exact ⟨bs,t,parsed,ran yes⟩

/-- Structural control reader for short ASCII examples. The replay
tree above checks each physical line and each join independently. -/
def physical (rev : List Char) : List Char → Option Program
  | [] => do return [← line (String.ofList rev.reverse)]
  | '\n' :: tail => do
    let entry ← line (String.ofList rev.reverse)
    return entry :: (← physical [] tail)
  | c :: tail => do
    guard (c.toNat < 128)
    physical (c::rev) tail

def candidate (s : String) : Option Bool := do
  let p ← physical [] (bytes s)
  let _ ← produced p
  return check p

end JsProof.Test262.StringDefaultHint
