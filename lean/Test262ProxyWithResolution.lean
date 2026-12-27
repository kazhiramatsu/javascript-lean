import Test262ProxyWith

/-!
The executable object environment resolves and rechecks a name at
distinct sites. Disappearance is handled by the strictness of the
reference. This includes strict closures created inside sloppy with.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s t u : World} {i : ObjectId} {x : String} {strict : Bool}
  {v : V} {e : Fault} {scope : Scope}

inductive Selected (s : World) (i : ObjectId) (x : String) : Signal Bool × World → Prop where
  | error {t : World} {e : Fault} : (probe .resolve i x).run s = some (.abrupt e,t) → Selected s i x (.abrupt e,t)
  | missing {t : World} : (probe .resolve i x).run s = some (.normal false,t) →
    Selected s i x (.normal false,t)
  | present {t : World} : (probe .resolve i x).run s = some (.normal true,t) →
    (checkMask i x).run t = some out → Selected s i x out

theorem selected_iff {out} : (hasBinding i x).run s = some out ↔ Selected s i x out := by
  constructor
  · intro done
    rw [hasBinding] at done
    obtain ⟨⟨result,after⟩,found,done⟩ := unpack done
    cases result with
    | abrupt => cases done; exact .error found
    | normal present =>
      cases present with
      | false => cases done; exact .missing found
      | true => exact .present found done
  · intro how
    rw [hasBinding]
    cases how with
    | error found => exact chain_abrupt found
    | missing found => rw [chain_normal found]; rfl
    | present found mask => rw [chain_normal found]; exact mask

theorem bound (hit : (hasBinding i x).run s = some (.normal true,t)) :
    (resolve x (i::scope)).run s = some (.normal ⟨x,some i⟩,t) := by
  rw [resolve,chain_normal hit]; rfl

theorem pass_outer (hit : (hasBinding i x).run s = some (.normal false,t)) :
    (resolve x (i::scope)).run s = (resolve x scope).run t := by
  rw [resolve,chain_normal hit]; rfl

theorem no_unscopables (miss : (probe .resolve i x).run s = some (.normal false,t)) :
    (resolve x (i::scope)).run s = (resolve x scope).run t :=
  pass_outer (selected_iff.mpr (.missing miss))

theorem has_abrupt (fault : (probe .resolve i x).run s = some (.abrupt e,t)) :
    (resolve x (i::scope)).run s = some (.abrupt e,t) := by
  rw [resolve]
  exact chain_abrupt (selected_iff.mpr (.error fault))

theorem selected_then_read
    (selected : (hasBinding i x).run s = some (.normal true,t)) :
    (readName (i::scope) strict x).run s = (readBinding i x strict).run t := by
  rw [readName,chain_normal (bound (scope := scope) selected)]
  rfl

theorem found_again (hit : (probe .read i x).run s = some (.normal true,t)) :
    (readBinding i x strict).run s = (get i (key x)).run t := by
  rw [readBinding,chain_normal hit]; rfl

theorem disappeared_read (gone : (probe .read i x).run s = some (.normal false,t)) :
    (readBinding i x true).run s = some (.abrupt .bindingGone,t) ∧
    (readBinding i x false).run s = some (.normal .undef,t) := by
  constructor <;> rw [readBinding,chain_normal gone] <;> rfl

theorem disappeared_write (gone : (probe .write i x).run s = some (.normal false,t)) :
    (writeBinding i x v true).run s = some (.abrupt .bindingGone,t) ∧
    (writeBinding i x v false).run s = (set i x v).run t := by
  constructor <;> rw [writeBinding,chain_normal gone] <;> rfl

theorem exists_write (present : (probe .write i x).run s = some (.normal true,t)) :
    (writeBinding i x v strict).run s = (set i x v).run t := by
  rw [writeBinding,chain_normal present]; rfl

theorem read_rechecks
    (first : (probe .resolve i x).run s = some (.normal true,t))
    (mask : (checkMask i x).run t = some (.normal true,u))
    {r : World} (second : (probe .read i x).run u = some (.normal true,r)) :
    (readName (i::scope) strict x).run s = (get i (key x)).run r :=
  (selected_then_read (selected_iff.mpr (.present first mask))).trans (found_again second)

theorem strict_delete
    (first : (probe .resolve i x).run s = some (.normal true,t))
    (mask : (checkMask i x).run t = some (.normal true,u))
    {r : World} (second : (probe .read i x).run u = some (.normal false,r)) :
    (readName (i::scope) true x).run s = some (.abrupt .bindingGone,r) :=
  (selected_then_read (selected_iff.mpr (.present first mask))).trans (disappeared_read second).1

theorem update_keeps_reference {ref : Reference} {old step sum : V} {r : World}
    (picked : (resolve x scope).run s = some (.normal ref,t))
    (read : (RefRead strict ref).run t = some (.normal old,u))
    (plus : (add old step).run u = some (.normal sum,r)) :
    (operation scope strict (.update x step)).run s = (RefWrite strict ref sum).run r := by
  rw [operation,chain_normal picked]
  rw [update,chain_normal read]
  rw [chain_normal plus]

theorem update_read_fault {ref : Reference} {step : V}
    (picked : (resolve x scope).run s = some (.normal ref,t))
    (read : (RefRead strict ref).run t = some (.abrupt e,u)) :
    (operation scope strict (.update x step)).run s = some (.abrupt e,u) := by
  rw [operation,chain_normal picked]
  rw [update]; exact chain_abrupt read
end JsProof.Test262.ProxyWith
