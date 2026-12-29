import Test262ErrorIdentityRealm

/-!
Slot observation for zero-argument Error and NativeError, SuppressedError with both fields undefined, and AggregateError of a pristine empty dense array (the empty input and freshly copied result have different identities). The projection allocates the final descriptors at creation since this fragment admits no intervening user callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

def arrayProto (r : Target) : ObjectId := if r = .other then 5 else 4

def emptyList (r : Target) : Object :=
  { prototype := some (arrayProto r)
    properties := [(varKey "length",.data (.primitive (.number .posZero)) true false false)] }

def before (h : Store) (r : Target) : Kind → Store
  | .aggregate => (place h false (emptyList r)).2
  | _ => h

def error (p : ObjectId) : Object := ErrorRender.make p none

def data (s : String) (v : V) := (varKey s,Descriptor.data v true false true)

def finalObject (p array : ObjectId) : Kind → Object
  | .basic _ => error p
  | .aggregate => {prototype := some p,properties := [data "errors" (.object array)]}
  | .suppressed => {prototype := some p,properties := [data "error" .undef,data "suppressed" .undef]}

def create (h : Store) (r : Target) (k : Kind) : V × Store :=
  let t := before h r k
  let p := r.proto k
  match k with
  | .aggregate =>
    let (i,u) := place t true (finalObject p (t.nodes.length + 1) .aggregate)
    (.object i,(place u false (emptyList r)).2)
  | .suppressed | .basic _ =>
    let (i,u) := place t true (finalObject p 0 k)
    (.object i,u)

theorem Ready.before {h : Store} (ok : Ready h) (r : Target) (k : Kind) :
    Ready (ErrorIdentity.before h r k) := by
  cases k with
  | aggregate => exact ok.placed _ _
  | basic | suppressed => exact ok

def Built (h : Store) (r : Target) (k : Kind) :=
  let t := before h r k
  let i := t.nodes.length
  let u := (create h r k).2
  (∀ call, Get call t (r.ctor k) prototypeKey (.object (r.ctor k)) 1 (.normal (.object (r.proto k)),t)) ∧
  (r = .child → Lineage.direct t (r.ctor k) = some (.normal (.object (Target.here.ctor k)),t) ∧
    Lineage.direct t (r.proto k) = some (.normal (.object (Target.here.proto k)),t)) ∧
  (create h r k).1 = .object i ∧ t.node i = none ∧
  u.node i = some (finalObject (r.proto k) (i+1) k) ∧
  Ready u ∧ isError u (.object i) = true

theorem built {h : Store} (ok : Ready h) (r : Target) (k : Kind) : Built h r k := by
  have t := ok.before r k
  refine ⟨t.proto r k,?_,?_,(before h r k).allocate_fresh {},?_⟩
  · intro hr
    cases hr
    exact t.super k
  · cases k <;> rfl
  · cases k with
    | basic f =>
      let o := error (r.proto (.basic f))
      exact ⟨place_node h true o,ok.placed true o,ok.live.fresh true o⟩
    | suppressed =>
      let o := finalObject (r.proto .suppressed) 0 .suppressed
      exact ⟨place_node h true o,ok.placed true o,ok.live.fresh true o⟩
    | aggregate =>
      let a := before h r .aggregate
      let o := finalObject (r.proto .aggregate) (a.nodes.length + 1) .aggregate
      have lt : a.nodes.length < (place a true o).2.nodes.length := by
        change a.nodes.length < (a.nodes ++ [o]).length
        rw [List.length_append]
        exact Nat.lt_succ_self _
      exact ⟨place_preserves false (emptyList r) (place_node a true o),
        (t.placed true o).placed false (emptyList r),
        (old_brand _ false (emptyList r) lt).trans (t.live.fresh true o)⟩

theorem aggregate_arrays (h : Store) (r : Target) :
    let t := before h r .aggregate
    let u := (create h r .aggregate).2
    t.node h.nodes.length = some (emptyList r) ∧
    u.node (t.nodes.length + 1) = some (emptyList r) ∧ h.nodes.length ≠ t.nodes.length + 1 := by
  let t := before h r .aggregate
  let o := finalObject (r.proto .aggregate) (t.nodes.length + 1) .aggregate
  have n : (place t true o).2.nodes.length = t.nodes.length + 1 := by
    change (t.nodes ++ [o]).length = _
    rw [List.length_append];rfl
  refine ⟨place_node _ false _,?_,?_⟩
  · have own := place_node (place t true o).2 false (emptyList r)
    rw [n] at own
    exact own
  · change h.nodes.length ≠ (h.nodes ++ [emptyList r]).length + 1
    rw [List.length_append]
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right _ _))

theorem Ready.create {h : Store} (ok : Ready h) (r : Target) (k : Kind) :
    Ready (ErrorIdentity.create h r k).2 ∧
    isError (ErrorIdentity.create h r k).2 (ErrorIdentity.create h r k).1 = true := by
  obtain ⟨_,_,id,_,_,next,yes⟩ := built ok r k
  exact ⟨next,id.symm ▸ yes⟩

end JsProof.Test262.ErrorIdentity
