import ObjectIntlNumeralScope
import ObjectIntlRelativeParts

/-!
The inner NumberFormat reads the resolved numberingSystem and
resolved locale, while the independent control sees the original
singleton tag. For common locale data those select the same pair.
Lift this identity to a UTF-16 substring witness for any numeric
partition, including grouping separators and directional marks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Numeral
open Values (Text)

def hidden (d : Catalog) (b : Text) (ext : Option Text) : Request :=
  let q := choose d ⟨b,ext,none⟩
  ⟨b,if q.retained then some q.system else none,some q.system⟩

theorem stable (d : Catalog) (b : Text) (ext : Option Text) :
    resolve d (hidden d b ext) = resolve d ⟨b,ext,none⟩ := by
  have plain : resolve d ⟨b,none,some d.defaultSystem⟩ = ⟨b,d.defaultSystem⟩ := by
    have h : choose d ⟨b,none,some d.defaultSystem⟩ = ⟨d.defaultSystem,false⟩ := by
      change revise d ⟨d.defaultSystem,false⟩ (some d.defaultSystem) = _
      rw [revise,ite_eq_right (fun hh => hh.1 rfl)]
    rw [resolve,h]; rfl
  cases ext with
  | none => exact plain
  | some e =>
    cases ok : d.supports e with
    | false =>
      have s : stage d (some e) = ⟨d.defaultSystem,false⟩ := by rw [stage,ok];rfl
      have h : choose d ⟨b,some e,none⟩ = ⟨d.defaultSystem,false⟩ := s
      have rhs : resolve d ⟨b,some e,none⟩ = ⟨b,d.defaultSystem⟩ := by rw [resolve,h]; rfl
      rw [hidden,h,rhs]
      exact plain
    | true =>
      have h : choose d ⟨b,some e,none⟩ = ⟨e,true⟩ := by
        change stage d (some e) = _
        rw [stage,ite_eq_left ok]
      rw [hidden,h,requested ok]
      exact same ok b

abbrev Digits := List (Text × Text)
abbrev Partition := ResultSlots → Nat → Digits

def body (ds : Digits) := ds.flatMap Prod.snd

def relative (u a z : Text) (ds : Digits) :=
  (Relative.makeParts u [.literal a,.number,.literal z] ds).flatMap Relative.Part.value

theorem expand (u : Text) (ds : Digits) :
    (Relative.expand u ds .number).flatMap Relative.Part.value = body ds := by
  unfold Relative.expand body
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]

theorem inserted (u a z : Text) (ds : Digits) :
    relative u a z ds = a ++ body ds ++ z := by
  have inner : Relative.makeParts u [.literal a,.number,.literal z] ds =
      ⟨[108,105,116,101,114,97,108],a,none⟩ ::
        (Relative.expand u ds .number ++ [⟨[108,105,116,101,114,97,108],z,none⟩]) := rfl
  rw [relative,inner,List.flatMap_cons,List.flatMap_append,expand]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem includes (d : Catalog) (b : Text) (ext : Option Text)
    (format : Partition) (n : Nat) (u a z : Text) :
    List.IsInfix (body (format (resolve d ⟨b,ext,none⟩) n))
      (relative u a z (format (resolve d (hidden d b ext)) n)) := by
  rw [stable,inserted]
  exact ⟨a,z,rfl⟩

end JsProof.Objects.Intl.Numeral
