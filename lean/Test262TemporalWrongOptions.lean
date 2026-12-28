import Test262TemporalWrongDisplay

/-!
Construct the two option records in order and use the live array
iterator. Diagnostic interpolation can safely stringify either one,
even after earlier exceptions have extended the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {fn : ObjectId} {xs : List V}

inductive Displayed (w : World S) (fn : ObjectId) : V → Prop where
  | undef : Displayed w fn .undef
  | object {a} : w.internal a = none →
      (∀ call, Conversion.Exotic.FromObject (display fn call) 1 w.heap a (some .string)
        (.normal (GeneratorMeta.str "[object Object]"),w.heap)) → Displayed w fn (.object a)

structure OptionOK (w : World S) (fn : ObjectId) (v : V) : Prop where
  message : Displayed w fn v
  overflow : Overflow w v

theorem optionStored (h : Printable w r fn) {x}
    (valid : Options.read false x .overflow = .next) :
    let z := w.push (optionObject r x) none
    ∀ u, z.extendsHeap u → OptionOK u fn (.object w.heap.nodes.length) := by
  obtain ⟨_,node,slot,ext⟩ := World.push_state w (optionObject r x) none
  intro z u later
  obtain ⟨seen,inside⟩ := later.2 _ _ node
  have read : IntrinsicOwn.Reads u.heap w.heap.nodes.length (key "overflow") (.primitive (.text x)) :=
    IntrinsicOwn.reads (w := true) (e := true) (c := true) seen (Object.own_put _ _ _)
  exact ⟨.object (inside.trans slot) (literalPrint (h.later (World.append ext later)) seen),
    .present rfl read valid⟩

def optionValues (a b : ObjectId) : List V := [.undef,.object a,.object b]

def BuiltOptions (r : Realm) (w : World S) (xs : List V) (i : ObjectId) (z : World S) :=
  let u := w.push (optionObject r (ascii "constrain")) none
  let y := u.push (optionObject r (ascii "reject")) none
  xs = optionValues w.heap.nodes.length u.heap.nodes.length ∧ TemporalTypes.Literal r y xs i z

theorem options (h : Printable w r fn) :
    ∃ xs i z, BuiltOptions r w xs i z ∧ TemporalTypes.Available z i xs.length 0 xs ∧
      w.extendsHeap z ∧ ∀ v, v ∈ xs → ∀ u, z.extendsHeap u → OptionOK u fn v := by
  let u := w.push (optionObject r (ascii "constrain")) none
  let y := u.push (optionObject r (ascii "reject")) none
  have wu : w.extendsHeap u := World.push_preserves _ _ _
  have uy : u.extendsHeap y := World.push_preserves _ _ _
  have first := optionStored h (x := ascii "constrain") rfl
  have second := optionStored (h.later wu) (x := ascii "reject") rfl
  let xs := optionValues w.heap.nodes.length u.heap.nodes.length
  obtain ⟨i,z,literal,read,yz⟩ := TemporalTypes.literal r y (vs := xs) (by change 3 ≤ Arrays.maxLength; decide)
  refine ⟨xs,i,z,⟨rfl,literal⟩,read,World.append wu (World.append uy yz),?_⟩
  intro v member stage ext
  have toNow := World.append yz ext
  unfold xs optionValues at member
  cases member with
  | head => exact ⟨.undef,.omitted rfl⟩
  | tail _ more =>
    cases more with
    | head => exact first stage (World.append uy toNow)
    | tail _ last =>
      cases last with
      | head => exact second stage toNow
      | tail _ no => cases no

end JsProof.Test262.TemporalWrong
