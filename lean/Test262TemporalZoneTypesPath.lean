import Test262TemporalZoneTypesOptions
import Test262TemporalZoneTypesSamples

/-!
A constructor checks its epoch first and requires a String time zone.
Other calls use ToTemporalTimeZoneIdentifier after their own argument
setup. Only the actual failing branch can supply the expected error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def constructorFailure : V → Option Fault
  | .primitive (.text []) => some .range
  | .primitive (.text _) => none
  | _ => some .type

theorem constructor {v : V} (bad : Bad w d v) (small : Empty v) :
    constructorFailure v = some (TemporalWrong.expected d v) := by
  cases bad with
  | @invalid s why eq _ =>
    change s = [] at small
    subst s d
    rfl
  | wrong h =>
    cases h with
    | primitive kind =>
      rename_i x
      cases x <;> first | rfl | cases kind
    | _ => rfl

def Path (strict : Bool) (r : Realm) (fn : ObjectId) (b : Entry) (i : ObjectId)
    (d later : Bool) (v : V) (w t : World S) : Prop :=
  match b with
  | .relative m => Relative strict r fn m i v w t
  | .zoned a => Record r a i later v w t
  | .constructZoned => w = t ∧ validInstant 0 = true ∧
      constructorFailure v = some (TemporalWrong.expected d v)
  | .instantText => Format r fn i v w t
  | .date => w = t ∧ Brand .date i v w ∧ Fallback w v
  | .dateTime | .instantZoned | .replace => w = t ∧ Brand b i v w

theorem path {later : Bool} (strict : Bool) (h : Live r te fn b w) (held : Bound r b i w)
    (bad : Bad w d v) (src : Origin r w v) (small : Empty v)
    (only : later = true → b = .zoned .compare) :
    ∃ t, Path strict r fn b i d later v w t ∧ w.extendsHeap t := by
  cases b with
  | relative m => exact relative strict v h held
  | zoned a =>
    exact record (later := later) v h held (fun eq => Entry.zoned.inj (only eq))
  | constructZoned => exact ⟨w,⟨rfl,by decide,constructor bad small⟩,World.unchanged _⟩
  | instantText => exact formatting v h held
  | date => exact ⟨w,⟨rfl,held.brand _,fallback h src⟩,World.unchanged _⟩
  | dateTime | instantZoned | replace => exact ⟨w,⟨rfl,held.brand _⟩,World.unchanged _⟩

def dispatch (b : Entry) (r : Realm) (te : TypeErrorInfo) (w : World S) (v : V) :
    Option (Objects.Completion V × World S) := do
  let error ← if b = Entry.constructZoned then constructorFailure v else failure w v
  return TemporalInvalid.raiseRange (errors r te error) w

structure Call (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i : ObjectId) (d later : Bool) (v : V) (w z : World S) : Prop where
  listed : b.target.Listed
  lookup : Resolved strict w.heap r.root (b.callee r) b.target
  called : r.calls (b.callee r) = true
  method : Lookup r b i w
  attempt : ∃ u, Path strict r fn b i d later v w u ∧
    dispatch b r te u v =
      some (TemporalInvalid.raiseRange (errors r te (TemporalWrong.expected d v)) u) ∧
    TemporalTypes.Caught r te u z (TemporalWrong.expected d v)
  preserved : Bound r b i z

theorem call {later : Bool} (strict : Bool) (h : Live r te fn b w) (held : Bound r b i w)
    (bad : Bad w d v) (src : Origin r w v) (small : Empty v)
    (only : later = true → b = .zoned .compare) :
    ∃ t, Call strict r te fn b i d later v w t ∧ w.extendsHeap t := by
  obtain ⟨u,args,wu⟩ := path strict h held bad src small only
  obtain ⟨z,caught,uz⟩ := (h.keep wu).caught (TemporalWrong.expected d v)
  have ext := World.append wu uz
  obtain ⟨found,called⟩ := h.resolve strict
  refine ⟨z,⟨included b,found,called,member h held,⟨u,args,?_,caught⟩,held.more ext⟩,ext⟩
  unfold dispatch
  split
  · rw [constructor bad small];rfl
  · rw [(bad.later wu).error];rfl

end JsProof.Test262.TemporalZoneTypes
