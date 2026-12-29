import Test262DescriptorGlobalSlotRecord

/-! Two Script-only forms. A fresh global slot may be defined,
updated and checked by the helper. Alternatively, the global object
itself is installed as a data value and observed through two aliases. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorGlobalSlot
open Objects
open Values (Text)
open DescriptorIntrinsicSlot (Plan code validates Transport transported)
open DescriptorScripts (bindName)
open Objects.Assign (bind_some_iff)
open Assignments (ascii)

inductive Job where
  | reference (obj desc : String) (key : Text)
  | change (key : Text) (p : Plan)
  deriving Lean.ToExpr, Repr

abbrev Program := List Job

def freshKey (key : Text) :=
  !key.isEmpty && key.all (fun u => 32 ≤ u && u < 127) &&
    DescriptorScripts.ordinaryName key &&
    !Realm.scriptNames.any (fun n => ascii n == key)

def start (strict : Bool) := bindName initial "#subject" (selfValue strict)

def accepts (strict helper : Bool) : Job → Option DescriptorScripts.Store
  | .reference x y k => do
    let t ← install strict x y k
    let u ← observe strict t x (.string k)
    observe strict u y Objects.Properties.Field.value.key
  | .change key p => do
    guard (freshKey key && validates p)
    DescriptorScripts.run strict helper (start strict) (code key p)

def Accepted (strict helper : Bool) : Job → DescriptorScripts.Store → Prop
  | .reference x y k,t =>
    ∃ a b, Installed strict x y k a ∧ Observed strict a x (.string k) b ∧
      Observed strict b y Objects.Properties.Field.value.key t
  | .change key p,t =>
    freshKey key = true ∧ Transport key p ∧
      DescriptorScripts.Sequence strict helper (start strict) (code key p) t

theorem accepted {strict helper q t} (ok : accepts strict helper q = some t) :
    Accepted strict helper q t := by
  cases q with
  | reference x y k =>
    rw [accepts] at ok
    obtain ⟨a,first,ok⟩ := bind_some_iff.mp ok
    obtain ⟨b,second,last⟩ := bind_some_iff.mp ok
    exact ⟨a,b,installed first,observed second,observed last⟩
  | change key p =>
    rw [accepts] at ok
    obtain ⟨both,steps⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨allowed,valid⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨allowed,transported key valid,DescriptorScripts.run_iff.mp steps⟩

def check (helper : Bool) : Program → Bool
  | [q] => (accepts false helper q).isSome && (accepts true helper q).isSome
  | _ => false

def Verified (helper : Bool) (p : Program) :=
  ∃ q, p = [q] ∧ ∀ strict, ∃ t, Accepted strict helper q t

theorem verified {helper p} (ok : check helper p = true) : Verified helper p := by
  obtain _|⟨q,tail⟩ := p
  · cases ok
  cases tail with
  | cons _ _ => cases ok
  | nil =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨q,rfl,?_⟩
    intro strict
    have valid : (accepts strict helper q).isSome = true := by
      cases strict
      · exact a
      · exact b
    cases done : accepts strict helper q with
    | none => rw [done] at valid;cases valid
    | some t => exact ⟨t,accepted done⟩

end JsProof.Test262.DescriptorGlobalSlot
