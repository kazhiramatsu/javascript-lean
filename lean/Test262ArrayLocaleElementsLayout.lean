import Test262ObjectLocaleRealm
import Test262ArrayLocaleElementsRead
import ObjectArrayDescriptor
import ObjectArrayJoinDense
import ObjectCountedLoop
import ObjectArrayLocale

/-!
Interpret every input list as an actual dense array. In the inherited
case, first extend the prototype at index one, then increase the length
of a fresh single-element array. The latter must have no own second slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option exponentiation.threshold 4096
open Assign (indexKey lengthKey)

def Cell.value : Cell → V
  | .missing => .undef
  | .nil => .primitive .null
  | .object => .object 0

def Layout.items : Layout → List Cell
  | .literal xs => xs
  | .inherited => [.object,.object]

def empty := Arrays.build none 0 []
def proto := (Arrays.writeElement empty 0 true (indexKey 1) (.object 0)).2
def singleton := Arrays.build (some 2) 1 [some (.object 0)]
def grown := (Arrays.changeSize singleton 1 true {} 2).2

def Layout.array : Layout → Object
  | .literal xs => ArrayJoin.Dense.array Cell.value xs
  | .inherited => grown

def Layout.parent : Layout → Object
  | .literal _ => empty
  | .inherited => proto

def Layout.heap (l : Layout) (n : Nat) : Heap Nat :=
  ⟨[({} : Object).put ObjectLocale.localeKey (.fresh (.object 1)),{},l.parent,l.array],n⟩

def Prepared : Layout → Prop
  | .literal xs => Arrays.literal none (xs.map (fun x => some x.value)) =
      some (Layout.literal xs).array
  | .inherited =>
    Arrays.writeElement empty 0 true (indexKey 1) (.object 0) = (true,proto) ∧
    proto.own (indexKey 1) = some (.fresh (.object 0)) ∧
    proto.own lengthKey = some (Arrays.lengthDesc 2 true) ∧
    Arrays.literal (some 2) [some (.object 0)] = some singleton ∧
    Arrays.fromNumber singleton 1 true {} (.ofNat 2) = some (true,grown) ∧
    grown.own (indexKey 1) = none ∧ grown.prototype = some 2

theorem built (l : Layout) (small : l.items.length ≤ Arrays.maxLength) : Prepared l := by
  cases l with
  | literal xs =>
    change xs.length ≤ _ at small
    change Arrays.literal _ _ = _
    rw [Arrays.literal,List.length_map,ite_eq_left small]
    rfl
  | inherited =>
    exact ⟨rfl,rfl,rfl,rfl,by rw [Arrays.fromNumber,Arrays.asLength_natural (by decide)];rfl,rfl,rfl⟩

theorem size (l : Layout) : l.array.own lengthKey =
    some (Arrays.lengthDesc l.items.length true) := by cases l <;> rfl

variable {l : Layout} {i : Nat} {x : Cell}

theorem selected (n : Nat) (small : l.items.length ≤ Arrays.maxLength)
    (hit : ArrayJoin.item l.items i = some x) :
    ∃ k, Search (l.heap n) 3 (indexKey i) 4 (some ⟨k,.fresh x.value⟩) := by
  cases l with
  | literal xs =>
    exact ⟨3,.own (o:=ArrayJoin.Dense.array Cell.value xs) rfl
      (ArrayJoin.Dense.property Cell.value small hit)⟩
  | inherited =>
    match i with
    | 0 => cases hit;exact ⟨3,.own (o:=grown) rfl rfl⟩
    | 1 => cases hit;exact ⟨2,.parent (o:=grown) rfl rfl rfl (.own (o:=proto) rfl rfl)⟩
    | _+2 => cases hit
end JsProof.Test262.ArrayLocaleElements
