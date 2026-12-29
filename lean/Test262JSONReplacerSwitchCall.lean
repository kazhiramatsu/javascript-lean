import Test262JSONInterceptor

/-! Immediate returns from string-keyed cases. A miss falls through
the switch to an explicit user throw. Repeated case labels select the
first matching arm. Every reached case observes the asserted null. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerSwitch
open Objects
open Values (Text)
open JSONStringValue (Term)
open JSONMethodState (State Info raise)
open JSONInterceptor (Body)
open GeneratorMeta (V)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

abbrev Arm := Text × Term

def choose (key : Text) : List Arm → Option Term
  | [] => none
  | (label,expr)::xs => if key = label then some expr else choose key xs

inductive Selected (key : Text) : List Arm → Option Term → Prop where
  | empty : Selected key [] none
  | found : Selected key ((key,expr)::xs) (some expr)
  | skip : key ≠ label → Selected key xs v → Selected key ((label,expr)::xs) v

theorem chosen (key : Text) (arms : List Arm) : Selected key arms (choose key arms) := by
  induction arms with
  | nil => exact .empty
  | cons head tail ih =>
    obtain ⟨label,expr⟩ := head
    rw [choose]
    split
    · next same => cases same;exact .found
    · next ne => exact .skip ne ih

def body (arms : List Arm) : Body := fun h _ key value => do
  guard (decide (value = .primitive .null))
  match choose key arms with
  | none => return raise h
  | some expr => JSONCallback.give h expr

theorem miss {arms key} (absent : choose key arms = none) (s : State) (recv : V) :
    body arms s recv key (.primitive .null) = some (raise s) := by
  rw [body,absent]
  rfl

theorem returned {arms h recv key value result t}
    (ok : body arms h recv key value = some (.normal result,t)) :
    value = .primitive .null ∧
      ∃ expr, Selected key arms (some expr) ∧ JSONMethodState.literal h expr = some (result,t) := by
  unfold body at ok
  obtain ⟨_,test,ok⟩ := bind_some_iff.mp ok
  refine ⟨of_decide_eq_true (acceptedGuard test),?_⟩
  cases selected : choose key arms with
  | none => rw [selected] at ok;cases ok
  | some expr =>
    rw [selected] at ok
    change JSONCallback.give h expr = _ at ok
    unfold JSONCallback.give at ok
    obtain ⟨⟨v,s⟩,got,last⟩ := bind_some_iff.mp ok
    cases last
    have hit := chosen key arms
    rw [selected] at hit
    exact ⟨expr,hit,got⟩

end JsProof.Test262.JSONReplacerSwitch
