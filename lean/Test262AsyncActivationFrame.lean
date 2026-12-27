import ObjectArgumentsMap
import ObjectPrototypeWalk

/-!
One-formal async calls with number actuals, no deletes and no
descriptor redefinitions. Materialize the live parameter map at each
write. The receiver fragment admits only unqualified calls and explicit
object receivers. Instance checks use the pristine intrinsic chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
open JsProof.Objects JsProof.Objects.Arguments JsProof.Objects.Assign

abbrev V := Objects.Value
def num (n : Nat) : V := .primitive (.number (.ofNat n))

structure Frame where
  args : Object
  a : Binding
  deriving DecidableEq

def linked (strict defaulted : Bool) : Bool := !strict && !defaulted

/-- In the one-formal calls the actual is a Number. A default initializer
is skipped but still makes the parameter list non-simple. -/
def enter (strict defaulted : Bool) (v : V) : Frame :=
  ⟨visible 0 [v],⟨v,linked strict defaulted⟩⟩

/-- Specialization of own [[Set]] on a present, fresh writable index.
The parameter-map update consumes the resulting data descriptor. -/
def Frame.writeIndex (f : Frame) (v : V) : Frame :=
  let o := f.args.put (indexKey 0) (.fresh v)
  ⟨o,f.a.sync (o.own (indexKey 0))⟩

def Frame.writeParameter (f : Frame) (v : V) : Frame :=
  ⟨if f.a.linked then f.args.put (indexKey 0) (.fresh v) else f.args,⟨v,f.a.linked⟩⟩

def Frame.slot (f : Frame) : Option V :=
  match f.args.own (indexKey 0) with
  | some (.data v ..) => some v
  | _ => none

def Frame.Bound (f : Frame) (l : Bool) (a i : V) : Prop :=
  f.a = ⟨a,l⟩ ∧ f.args.own (indexKey 0) = some (.fresh i) ∧
    f.args.own lengthKey = some (size 1) ∧ f.a.coherent (f.args.own (indexKey 0))

theorem initial (strict defaulted : Bool) (v : V) :
    (enter strict defaulted v).Bound (linked strict defaulted) v v := by
  have index : (visible 0 [v]).own (indexKey 0) = some (.fresh v) :=
    initial_index 0 [v] 0 (by decide : 1 ≤ Arrays.maxLength) (by decide)
  exact ⟨rfl,index,initial_length _ _,fun _ => ⟨true,true,index⟩⟩

theorem after_index {f l a i} (live : Frame.Bound f l a i) (v : V) :
    (f.writeIndex v).Bound l (if l then v else a) v := by
  let o := f.args.put (indexKey 0) (.fresh v)
  refine ⟨?_,Object.own_put ..,?_,sync_coherent _ _⟩
  · change f.a.sync (o.own (indexKey 0)) = _
    rw [live.1,show o.own (indexKey 0) = some (.fresh v) from Object.own_put ..]
    cases l <;> rfl
  · exact (index_frame _ _ _ (by decide : 0 < Arrays.maxLength)).trans live.2.2.1

theorem after_parameter {f l a i} (live : Frame.Bound f l a i) (v : V) :
    (f.writeParameter v).Bound l v (if l then v else i) := by
  unfold Frame.Bound Frame.writeParameter
  rw [live.1]
  cases l with
  | false => exact ⟨rfl,live.2.1,live.2.2.1,fun h => by cases h⟩
  | true =>
    exact ⟨rfl,Object.own_put ..,
      (index_frame _ _ _ (by decide : 0 < Arrays.maxLength)).trans live.2.2.1,
      fun _ => ⟨true,true,Object.own_put ..⟩⟩

theorem Frame.Bound.read {f l a i} (live : Frame.Bound f l a i) :
    f.a.value = a ∧ f.slot = some i := by
  constructor
  · rw [live.1]
  · unfold Frame.slot
    rw [live.2.1]
    rfl

/-- Both directions of aliasing. This theorem does not assume equal
values or a specific mode, and includes descriptor coherence after
both writes. Its second postcondition is conditional on executing the
second write. The client short-circuits on its first assertion. -/
theorem aliases (strict defaulted : Bool) (v x y : V) :
    let l := linked strict defaulted
    let s := (enter strict defaulted v).writeIndex x
    s.Bound l (if l then x else v) x ∧
    (s.writeParameter y).Bound l y (if l then y else x) :=
  ⟨after_index (initial ..) _,after_parameter (after_index (initial ..) _) _⟩

inductive Receiver where
  | absent
  | explicit (id : ObjectId)
  deriving DecidableEq

def bindThis (global : ObjectId) (strict : Bool) : Receiver → V
  | .absent => if strict then .undef else .object global
  | .explicit id => .object id

theorem direct (global : ObjectId) :
    bindThis global false .absent = .object global ∧ bindThis global true .absent = .undef :=
  ⟨rfl,rfl⟩

theorem via_call (global id : ObjectId) (strict : Bool) :
    bindThis global strict (.explicit id) = .object id := rfl

/-- Stable identities 0, 1, 2 for Object.prototype, Promise.prototype and
the returned instance. Only their ordinary prototype links are used. -/
def realm : Heap Unit :=
  ⟨[{}, {prototype := some 0}, {prototype := some 1}],()⟩

def promiseInstance : Option Bool := do
  let p ← realm.node 2
  Prototypes.walk realm 1 p.prototype 1

theorem fresh_instance : promiseInstance = some true ∧
    Reach realm 2 1 ∧ Prototypes.leads realm (some 1) 1 :=
  ⟨rfl,.edge (n := {prototype := some 1}) rfl rfl,
    (Prototypes.walk_iff (h := realm) (proto := some 1) (i := 1) (fuel := 1)
      (hit := true) rfl).mp rfl⟩

end JsProof.Test262.AsyncActivation
