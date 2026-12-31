import ObjectIntlSubsecondRangeRows
import ObjectIntlDateClipResult
import Test262ObjectBoxNumbers
import Test262Reflexivity

/-!
Derive the two date values used for separator discovery from
left-associated binary64 multiplication and actual TimeClip. Model find
as a dense left-to-right walk. The source condition short-circuits
before inspecting source when the type is not literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond.Range
open NumberSpan (Item Origin Created textValue)
open ListParts (Seen)
open Options (ascii field)
open ArrayJoin (item)
open Values (Number Text)
set_option exponentiation.threshold 4096

def instant (n : Nat) := do
  let v ← Test262.ObjectBox.numeric true (.ofNat n) (.ofNat 86400)
  Test262.ObjectBox.numeric true v (.ofNat 1000)

theorem times : instant 1 = some (.ofNat 86400000) ∧
    instant 366 = some (.ofNat 31622400000) ∧
    DateClip.Returned true (.ofNat 86400000) (some (.ofNat 31622400000)) (86400000,some 31622400000) :=
  ⟨by kernel_rfl,by kernel_rfl,DateClip.returned (by kernel_rfl) true⟩

def test (p : Item) :=
  decide (p.kind = ascii "literal") && decide (p.origin.name = ascii "shared")

def find : List Item → Option Text
  | [] => none
  | p::ps => if test p then some p.value else find ps

variable {h : Heap Unit} {id : ObjectId}

structure Examined (h : Heap Unit) (id : Nat) (p : Item) : Prop where
  kind : Seen h id (field "type") (textValue p.kind)
  origin : p.kind = ascii "literal" → Seen h id (field "source") (textValue p.origin.name)

theorem examined {p : Item} (node : h.node id = some (NumberSpan.entry p)) : Examined h id p :=
  ⟨fun _ => ⟨_,.own node rfl,.data⟩,fun _ _ => ⟨_,.own node rfl,.data⟩⟩

inductive Finds (h : Heap Unit) (id : Nat) : Nat → List Item → Option Text → Prop where
  | stop : Finds h id k [] none
  | first : Seen h id (Assign.indexKey k) (.object (id+1+k)) →
      Examined h (id+1+k) p → test p = true →
      Seen h (id+1+k) (field "value") (textValue p.value) →
      Finds h id k (p::ps) (some p.value)
  | next : Seen h id (Assign.indexKey k) (.object (id+1+k)) →
      Examined h (id+1+k) p → test p = false → Finds h id (k+1) ps result →
      Finds h id k (p::ps) result

theorem finds {xs : List Item} (good : Created id xs h) (small : xs.length ≤ Arrays.maxLength)
    (k : Nat) (rest : List Item) (atIndex : ∀ j, item xs (k+j) = item rest j) :
    Finds h id k rest (find rest) := by
  induction rest generalizing k with
  | nil => exact .stop
  | cons p ps ih =>
    have hit : item xs k = some p := atIndex 0
    have read := NumberSpan.index good.receiver small hit
    have node := good.values _ _ hit
    rw [find]
    split
    next hit => exact .first read (examined node) hit (fun _ => ⟨_,.own node rfl,.data⟩)
    next no =>
      refine .next read (examined node) (Bool.eq_false_iff.mpr no) (ih _ ?_)
      intro j
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact atIndex (j+1)

def Discovered (xs : List Item) (sep : Text) : Prop :=
  ∀ h : Heap Unit, let t := NumberSpan.create h xs
    Seen t h.nodes.length Assign.lengthKey (ArrayCallback.indexValue xs.length) ∧
      Finds t h.nodes.length 0 xs (some sep)

theorem discovered {xs : List Item} {sep : Text} (small : xs.length ≤ Arrays.maxLength)
    (present : find xs = some sep) : Discovered xs sep := by
  intro h
  have good := NumberSpan.created h xs
  exact ⟨NumberSpan.length good.receiver,present ▸
    finds good small 0 xs (fun j => by rw [Nat.zero_add])⟩

end JsProof.Objects.Intl.Subsecond.Range
