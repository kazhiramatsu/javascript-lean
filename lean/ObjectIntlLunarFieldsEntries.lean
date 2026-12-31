import ObjectIntlEntryPairs
import ObjectIntlOptions

/-!
Object.entries constructs fresh two-element pairs, in source order,
for the related year, month and day. This table stores JS Number
values. A part is always a different object from its expected record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open Values (Text Number)
open Options (ascii field)

structure Fields where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def number (n : Nat) : Value := .primitive (.number (.ofNat n))

def entries (x : Fields) : Enumerate.Fields :=
  [(ascii "relatedYear",number x.year),(ascii "month",number x.month),
   (ascii "day",number x.day)]

def record (x : Fields) : Object :=
  { prototype:=some 0,
    properties := [(field "relatedYear",.fresh (number x.year)),
      (field "month",.fresh (number x.month)),(field "day",.fresh (number x.day))] }

def base (x : Fields) : Heap Unit :=
  ⟨[{},BindPair.parent,BindPair.proto,record x],()⟩

theorem listed (x) : EntryPairs.Origin (base x) 3 (entries x) := by
  refine ⟨⟨rfl,rfl,rfl⟩,by change 3 ≤ Arrays.maxLength; decide,record x,rfl,rfl,?_⟩
  intro p inside
  cases inside with
  | head => rfl
  | tail _ tail =>
    cases tail with
    | head => rfl
    | tail _ last =>
      cases last with
      | head => rfl
      | tail _ none => cases none

def Destructured (x : Fields) :=
  ∃ t j ids, EntryPairs.Visit (base x) t 3 (entries x) j ids

theorem destructured (x) : Destructured x :=
  EntryPairs.visited (listed x)

end JsProof.Objects.Intl.LunarFields
