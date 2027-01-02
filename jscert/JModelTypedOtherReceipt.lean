import JModelTypedOtherViews

/-!
Distinguish a property receiver, including the proxy-backed cases,
from a second integer-indexed object. Check the resulting own descriptor
against a freshly converted typed element when the claim requires it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedOtherReceipt
open Test262 Objects Test262.TypedOtherSet
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedOtherRoute (route route_iff)
open TypedOtherViews (Prepared Checked prepared_iff checked_iff)
open TypedArrayWrite (fromView)
open TypedArrayStates (callbackId)
variable {e : Element} {le big two : Bool} {a : Snapshot} {k : TypedOtherSet.Index}
  {claim : TypedOtherSet.Claim} {p : Place} {t : Trial} {o : Observation}

def Own (a : Snapshot) (k : TypedOtherSet.Index) (d : Option Descriptor) :=
  Ends (TypedArrayIndexComposition.descriptor a k.number) () d ()

theorem own_iff : Own a k d ↔ a.descriptor k.number = d := by
  unfold Own Ends
  rw [Flow.Linear.Query.trace,TypedArrayIndexComposition.descriptor_eq,Option.some.injEq]

def Seen (big le : Bool) (k : TypedOtherSet.Index) (e : Element) (a : Snapshot) : Observation → Prop
  | .absent => Own a k none
  | .one => Own a k (some (.fresh (.primitive (scalar big 1))))
  | .two => big = true ∧ Own a k (some (.fresh (.primitive (.big 2))))
  | .converted =>
    big = false ∧ ∃ d z, Prepared e le (unbox big) d false z ∧
      Checked z .zero d true ∧ Own a k (some (.fresh (.primitive d)))
  | .same => False

theorem seen_iff : Seen big le k e a o ↔ Saw big le k e a o := by
  cases o with
  | absent | one => exact own_iff
  | two => exact and_congr Iff.rfl own_iff
  | converted =>
    exact and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
      and_congr prepared_iff (and_congr checked_iff own_iff))
  | same => exact Iff.rfl

def Property (a : Snapshot) (big : Bool) (t : Trial) (k : TypedOtherSet.Index) (p : Place) :=
  t.input = TypedOtherSet.tracked ∧ t.command.chain = p.chain ∧ p.Origin big a k.key ∧
  ∃ mode after, Ends (route a k.key k.number p.id t.input (p.backend k.key))
    (p.initial big k.key) (mode,t.command.expects) after ∧
    p.test big k.key after t.expect = true ∧ p.side after t.extra = true

theorem property_iff : Property a big t k p ↔ LocalEffect a big t k p := by
  constructor
  · rintro ⟨value,same,path,mode,after,ran,seen⟩
    exact ⟨value,same,path,mode,after,route_iff.mp ran,seen⟩
  · intro done
    obtain ⟨mode,after,ran,seen⟩ := done.receipt
    exact ⟨done.tracked,done.entry,done.path,mode,after,route_iff.mpr ran,seen⟩

def View (a : Snapshot) (e : Element) (le big : Bool) (k : TypedOtherSet.Index)
    (two : Bool) (claim : TypedOtherSet.Claim) :=
  ∃ b mode after, Prepared e le (scalar big 1) (scalar big 1) two b ∧
    Ends (route a k.key k.number callbackId claim.value (typed (fromView b) big k))
      (load b 0) (mode,claim.command.expects) after ∧
    after.heap.extra = 0 ∧ Seen big le k e ((fromView b).snapshot after) claim.observed

theorem view_iff : View a e le big k two claim ↔ TypedEffect a e le big k two claim :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr prepared_iff (and_congr route_iff (and_congr Iff.rfl seen_iff))

def At (e : Element) (le big : Bool) (key : Option TypedOtherSet.Index) (t : Trial) :=
  let k := t.indexed key
  ∃ a, Prepared e le (scalar big 0) (scalar big 0) t.doubled a ∧
    Checked a k (scalar big 0) t.present ∧ t.command.Holds t.command.expects t.input ∧
    match t.receiver with
    | .property p => Property a big t k p
    | .typed two => View a e le big k two t.claim

theorem at_iff : At e le big idx t ↔ t.effect e le big idx := by
  refine exists_congr fun a =>
    and_congr prepared_iff (and_congr checked_iff (and_congr Iff.rfl ?_))
  cases t.receiver with
  | property => exact property_iff
  | typed => exact view_iff

end JsProof.JSCert.Registered.TypedOtherReceipt
