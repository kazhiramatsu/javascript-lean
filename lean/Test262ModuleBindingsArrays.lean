import Test262ModuleBindingsNames

/-!
A captured read must be unresolvable. A temporal dead zone would also
throw during the typeof in the catch block and cannot produce the pair.
An exported result array is addressed by its defining location, including
when the consumer renames the import.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive Objects

def text (str : String) : Datum := .text ((bytes str).map Char.toNat)
def pair := [text "ReferenceError",text "undefined"]

def allocate (s : World) (k : Location) : Option World := do
  let env ← initializeValue s.env k undef
  return {s with env, arrays := (k,[])::s.arrays}

def capture (s : World) (m x a : String) : Option World := do
  let ref : Location := ⟨m,x⟩
  let array : Location := ⟨m,a⟩
  guard (decide (value s ref = some (.raised .reference)))
  guard (decide (typeOf s ref = some (.value (string "undefined"))))
  let owner ← s.address array
  let xs ← s.array array
  guard (xs.length + 2 < 4294967296)
  let events := Event.caught owner x "ReferenceError" "undefined" :: s.events
  return {s with arrays := (owner,xs ++ pair)::s.arrays, events}

def element : List Datum → Nat → Option Datum
  | [],_ => none
  | v::_,0 => some v
  | _::rest,n+1 => element rest n

def select (xs : List Datum) : Index → Option Datum
  | .length => some (.number (Number.ofNat xs.length))
  | .item n => element xs n

def read (s : World) (k : Location) (i : Index) (expected : Datum) : Option World := do
  let owner ← s.address k
  let xs ← s.array k
  let d ← select xs i
  guard (Harness.same d expected)
  return {s with checks := s.checks + 1, events := .observed owner i d :: s.events}

theorem own_contents (s : World) (k xs) : contents k ((k,xs)::s.arrays) = some xs := by
  rw [contents,ite_eq_left rfl]

theorem by_reference {s : World} {k owner b marker}
    (binding : slot k s.env = some (.indirect owner))
    (cell : slot owner s.env = some (.direct b (some marker))) :
    s.array k = contents owner s.arrays := by
  rw [World.array,World.address,binding]
  change (slot owner s.env >>= _) = _
  rw [cell]
  rfl

theorem captured {s m x a t} (ok : capture s m x a = some t) :
    s.missing ⟨m,x⟩ = true ∧ t.env = s.env ∧
    ∃ owner xs, s.address ⟨m,a⟩ = some owner ∧ s.array ⟨m,a⟩ = some xs ∧
      contents owner t.arrays = some (xs ++ pair) ∧
      t.events = .caught owner x "ReferenceError" "undefined" :: s.events := by
  unfold capture at ok
  obtain ⟨_,first,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,second,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨owner,addr,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨xs,list,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  refine ⟨?_,rfl,owner,xs,addr,list,own_contents s _ _,rfl⟩
  have got := of_decide_eq_true (ModuleTree.allowed first)
  have kind := of_decide_eq_true (ModuleTree.allowed second)
  cases missing : s.missing ⟨m,x⟩ with
  | true => rfl
  | false =>
    rw [typeOf,missing] at kind
    change (value s ⟨m,x⟩ >>= _) = _ at kind
    rw [got] at kind
    cases kind

theorem observed {s k i expected t} (ok : read s k i expected = some t) :
    ∃ owner xs, s.address k = some owner ∧ s.array k = some xs ∧
      select xs i = some expected ∧ t.checks = s.checks + 1 ∧ t.arrays = s.arrays := by
  unfold read at ok
  obtain ⟨owner,addr,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨xs,list,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,atIndex,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  cases (Harness.same_iff _ _).mp (ModuleTree.allowed same)
  exact ⟨owner,xs,addr,list,atIndex,rfl,rfl⟩

end JsProof.Test262.ModuleBindings
