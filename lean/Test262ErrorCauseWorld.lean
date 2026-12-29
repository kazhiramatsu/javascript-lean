import Test262ErrorCauseProbe
import Test262ErrorIdentityCreate

/-!
The constructor kind determines the intrinsic realm address. Existing heap nodes and all their bindings survive fresh allocations and targeted updates. Distinguish omitting options, passing an empty object and supplying an own value of any type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target Kind)
open ErrorRender (noGetters)

abbrev Store := ErrorIdentity.Store

structure Extension (h t : Store) : Prop where
  size : h.nodes.length ≤ t.nodes.length
  keeps : ∀ i o, h.node i = some o → t.node i = some o

variable {h t u : Store}

theorem Extension.refl (h : Store) : Extension h h :=
  ⟨Nat.le_refl _,fun _ _ p => p⟩

theorem Extension.trans (a : Extension h t) (b : Extension t u) : Extension h u :=
  ⟨Nat.le_trans a.size b.size,fun i o p => b.keeps i o (a.keeps i o p)⟩

theorem Extension.add (h : Store) (b : Bool) (o : Object) : Extension h (place h b o).2 := by
  have le : h.nodes.length ≤ (h.nodes ++ [o]).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  exact ⟨by cases b <;> exact le,fun _ _ seen => ErrorIdentity.place_preserves b o seen⟩

theorem Extension.edit (a : Extension h t) (eq : Changed t u h.nodes.length) :
    Extension h u :=
  ⟨by rw [eq.1];exact a.size,fun i o node =>
    (eq.2.2 i (Nat.ne_of_lt (Heap.node_lt node))).trans (a.keeps i o node)⟩

theorem after_edit (valid : Ready t) (large : seed.nodes.length ≤ i)
    (change : Changed t u i) : Ready u := by
  have equiv (x : V) : ErrorIdentity.isError u x = ErrorIdentity.isError t x := by
    cases x with
    | primitive | symbol => rfl
    | object j =>
      unfold ErrorIdentity.isError ErrorRender.ownsData
      rw [change.2.1]
  refine ⟨?_,fun j lt => (equiv _).trans (valid.absent j lt),?_,?_⟩
  · intro j hit
    rw [change.2.1] at hit
    rw [change.1]
    exact valid.live _ hit
  · intro j o node
    have lt := Nat.lt_of_lt_of_le (Heap.node_lt node) large
    exact (change.2.2 j (Nat.ne_of_lt lt)).trans (valid.keeps _ _ node)
  · rw [change.1];exact valid.length

def plain : Object := {prototype := some 0}
def optionObject (v : V) : Object := plain.put causeKey (.fresh v)
def messageObject (p : ObjectId) (s : Text) :=
  (ErrorRender.make p none).put messageKey (hidden (text s))

inductive Choice where
  | omitted | empty | supplied (value : V)

def Choice.prepare (h : Store) : Choice → V × Store
  | .omitted => (.undef,h)
  | .empty => (.object h.nodes.length,(place h false plain).2)
  | .supplied v => (.object h.nodes.length,(place h false (optionObject v)).2)

def Choice.value : Choice → Option V
  | .supplied v => some v
  | _ => none

def Choice.result (o : Object) : Choice → Object
  | .supplied v => o.put causeKey (hidden v)
  | _ => o

inductive Input (h : Store) : V → Choice → Prop where
  | omitted : Input h .undef .omitted
  | empty : h.node i = some plain → Input h (.object i) .empty
  | supplied : h.node i = some (optionObject v) → Input h (.object i) (.supplied v)

theorem Choice.prepared (ok : Ready h) (q : Choice) :
    let arg := (q.prepare h).1
    let t := (q.prepare h).2
    Input t arg q ∧ Extension h t ∧ Ready t := by
  cases q with
  | omitted => exact ⟨.omitted,.refl _,ok⟩
  | empty => exact ⟨.empty (ErrorIdentity.place_node _ false _),.add _ _ _,ok.placed _ _⟩
  | supplied v => exact ⟨.supplied (ErrorIdentity.place_node _ false _),.add _ _ _,ok.placed _ _⟩

theorem Input.keep (arg : Input h x q) (ext : Extension h t) : Input t x q := by
  cases arg with
  | omitted => exact .omitted
  | empty hit => exact .empty (ext.keeps _ _ hit)
  | supplied hit => exact .supplied (ext.keeps _ _ hit)

def Choice.apply (h : Store) (i : ObjectId) (o : Object) : Choice → Store
  | .supplied v => h.setNode i (o.put causeKey (hidden v))
  | _ => h

theorem Input.applied (ok : Ready h) (arg : Input h x q) (node : h.node i = some o)
    (ext : o.extensible = true) (fresh : o.own causeKey = none)
    (call : Calls (List ObjectId)) :
    let t := q.apply h i o
    Installed (ordinary call) h i x (.normal (),t) ∧ Changed h t i ∧
    t.node i = some (q.result o) := by
  have fuel : 2 ≤ h.nodes.length := Nat.le_trans (by decide) ok.length
  cases arg with
  | omitted => exact ⟨rfl,.refl _ _,node⟩
  | @empty j hit =>
    have miss : Search h j causeKey 2 none :=
      .parent hit rfl rfl (.missing (ok.keeps 0 {} rfl) rfl rfl)
    have test : (ordinary call).has h j causeKey = some (.normal false,h) :=
      Proxies.Presence.direct_iff.mpr ⟨none,miss.mono fuel,rfl⟩
    exact ⟨install_iff.mp (no_get test _),.refl _ _,node⟩
  | @supplied j v hit =>
    have key : (optionObject v).own causeKey = some (.fresh v) := Object.own_put _ _ _
    have seen : Search h j causeKey 2 (some ⟨j,.fresh v⟩) := .own hit key
    have test : (ordinary call).has h j causeKey = some (.normal true,h) :=
      Proxies.Presence.direct_iff.mpr ⟨_,seen.mono fuel,rfl⟩
    have get : (ordinary call).get h j causeKey = some (.normal v,h) :=
      get_iff.mp ⟨_,seen.mono fuel,.data⟩
    exact ⟨install_iff.mp (present test get node ext fresh),changed _ _ _,Heap.node_setNode node _⟩

end JsProof.Test262.ErrorCause
