import Test262HarnessDeepKeys

/-!
Primitive comparison collapses signed zero and equates NaN with itself, preserving types and symbol identities. Arrays compare lengths before cells. Distinct map and set tags exit before iteration. Since map iterator entries are fresh dense pairs with no external aliases, each yields a key comparison followed by a value comparison. Reads are effect-free in this data-only heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive View where
  | optional (v : V)
  | scalar (v : V)
  | object (i : ObjectId) (brand : Slot)

def view (s : Store) : V → Option View
  | .primitive .null => some (.optional (.primitive .null))
  | .primitive .undef => some (.optional .undef)
  | .object i => do
    let brand ← slot s i
    match brand with
    | .wrapper v =>
      guard (read s i (key "valueOf") = some (.object 39))
      pure (.scalar v)
    | _ => pure (.object i brand)
  | x => some (.scalar x)

theorem unboxed {s i x} (boxed : slot s i = some (.wrapper x))
    (method : read s i (key "valueOf") = some (.object 39)) :
    view s (.object i) = some (.scalar x) := by
  rw [view,boxed]
  change (guard (read s i (key "valueOf") = some (.object 39)) >>= fun _ =>
    some (View.scalar x)) = _
  rw [method];rfl

def scalar (x y : V) := HarnessSelf.equal (Keyed.canonical x) (Keyed.canonical y)

theorem scalar_iff (x y : V) :
    scalar x y = true ↔ Keyed.canonical x = Keyed.canonical y := HarnessSelf.same_iff _ _

theorem symbol_iff (i j) : scalar (.symbol i) (.symbol j) = true ↔ i = j := by
  rw [scalar_iff]
  exact ⟨fun eq => by cases eq; rfl,fun eq => congrArg (fun z => Keyed.canonical (.symbol z)) eq⟩

inductive Pair where
  | values (x y : V)
  | unequal

def zip : List V → List V → List Pair
  | [],[] => []
  | x::xs,y::ys => .values x y :: zip xs ys
  | _,_ => [.unequal]

def entriesTogether (paired : Bool) : List Keyed.Entry → List Keyed.Entry → List Pair
  | [],[] => []
  | x::xs,y::ys => .values x.key y.key ::
      (if paired then .values x.value y.value :: entriesTogether paired xs ys
       else entriesTogether paired xs ys)
  | _,_ => [.unequal]

def properties (s : Store) (i j : Nat) : List Nat → List Nat → Option (List Pair)
  | [],[] => some []
  | x::xs,y::ys => do
    if x = y then
      let left ← read s i (.string [x])
      let right ← read s j (.string [y])
      pure (.values left right :: (← properties s i j xs ys))
    else pure [.unequal]
  | _,_ => none

def structural (s : Store) (i j : Nat) : Option (List Pair) := do
  let xs ← names s i
  let ys ← names s j
  if xs.length = ys.length then properties s i j (sort xs) (sort ys)
  else pure [.unequal]

def iterator (s : Store) (i : ObjectId) (xs : Keyed.Table) : Option (List Keyed.Entry) := do
  guard (read s i (.symbol 1) = some (.object 40))
  pure (Keyed.elements xs)

theorem visited {s i xs es} (ok : iterator s i xs = some es) :
    read s i (.symbol 1) = some (.object 40) ∧ Keyed.Visits xs (.openAt 0) es := by
  obtain ⟨_,method,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨gate.mp method,Keyed.visits_all _⟩

def byKind (s : Store) (i j : Nat) (a b : Slot) : Option (List Pair) := do
  match a,b with
  | .ordinary,.ordinary => structural s i j
  | .array n,.array m =>
    if n = m then pure (zip (← elements s i n) (← elements s j m))
    else pure [.unequal]
  | .collection left xs,.collection right ys =>
    guard (left = right)
    pure (entriesTogether left (← iterator s i xs) (← iterator s j ys))
  | _,_ => pure [.unequal]

def opening (s : Store) (i j : Nat) (a b : Slot) : Option (List Pair) := do
  if i = j then return []
  let tagA ← read s i (.symbol 0)
  let tagB ← read s j (.symbol 0)
  if HarnessSelf.equal tagA tagB then byKind s i j a b else pure [.unequal]

theorem different_tag {s i j a b x y} (diff : i ≠ j)
    (left : read s i (.symbol 0) = some x) (right : read s j (.symbol 0) = some y)
    (tag : x ≠ y) : opening s i j a b = some [.unequal] := by
  unfold opening
  rw [ite_eq_right diff]
  have no : HarnessSelf.equal x y = false := by
    cases eq : HarnessSelf.equal x y with
    | false => rfl
    | true => exact False.elim (tag ((HarnessSelf.same_iff _ _).mp eq))
  rw [left]
  change (read s j (.symbol 0) >>= fun t =>
    if HarnessSelf.equal x t then byKind s i j a b else some [Pair.unequal]) = _
  rw [right]
  change (if HarnessSelf.equal x y then byKind s i j a b else some [Pair.unequal]) = _
  rw [no]; rfl

end JsProof.Test262.HarnessDeep
