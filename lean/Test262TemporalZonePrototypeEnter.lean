import Test262TemporalZonePrototypeCompute

/-!
Resolve each constructor and method. A direct comparison constructs
its other argument on every call. Member lookup precedes allocation
of the optional settings object and the brand check at method entry.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)
open TemporalInvalid (MemberLookup Enters New)
open TemporalFast (enabled content)

inductive Arguments (s : Site) (i : ObjectId) (w : World Unit) : ObjectId → World Unit → Prop where
  | direct : s.op ≠ .round → Arguments s i w i w
  | relative : s.op = .round → Settings s i w b t → Arguments s i w b t

structure Made (strict : Bool) (s : Site) (w : World Unit) (x : Input)
    (j : ObjectId) (y : Payload) (t : World Unit) : Prop where
  resolved : Resolved strict w.heap 0 3 (.ctor s.family.name)
  valid : x.Valid y
  new : New (realm s) w x j t
  ready : Ready (realm s) t s.family j
  payload : t.internal j = some y

inductive Entered (strict : Bool) (s : Site) (w : World Unit) (i : ObjectId) :
    Task → Option Payload → World Unit → Prop where
  | copy : s.op = .fromString → Entered strict s w i .fromValue none w
  | compare : s.op = .compare → Made strict s w x j y t →
      Entered strict s w i (.compare first x) (some y) t
  | member : s.op.proto = true → Made strict s w x j y t →
      MemberLookup (realm s) s t j → Arguments s i t b u →
      Enters s u j [.object b] → Entered strict s w i (.member x) (some y) u

variable {s : Site} {op : TemporalInvalid.Op} {w u t z : World Unit} {q : Task}
  {i j : ObjectId} {strict : Bool} {peer : Option Payload} {x : Input}
  {a : Civil} {n : Int} {out : ISO.Result}

theorem actual (i : ObjectId) (h : Pristine (realm s) 23 w) :
    ∃ b t, Arguments s i w b t ∧ w.extendsHeap t := by
  by_cases r : s.op = .round
  · obtain ⟨_,_,p,ext⟩ := options i h
    exact ⟨_,_,.relative r p,ext⟩
  exact ⟨_,_,.direct r,World.unchanged _⟩

theorem make (strict : Bool) (live : Live (realm s) s w)
    (hit : literal s.family x = some peer) :
    ∃ j y t, peer = some y ∧ Made strict s w x j y t ∧ w.extendsHeap t := by
  unfold literal at hit
  obtain ⟨_,fam,hit⟩ := Exact.next hit
  obtain ⟨y,value,hit⟩ := Exact.next hit
  cases hit
  have ok : TemporalInvalid.appropriate s.family x = true := by
    rw [TemporalInvalid.appropriate,value,decide_eq_true (enabled fam)]
    rfl
  obtain ⟨j,u,made,ready,wu⟩ := TemporalInvalid.new_value (realm s) w ok
  exact ⟨j,y,u,rfl,⟨TemporalBuiltin.resolved strict (.ctor live.first),TemporalConstruct.valid value,
    made,ready,(content made (World.unchanged _)).trans value⟩,wu⟩

theorem enter (strict : Bool) (i : ObjectId) (live : Live (realm (target op)) (target op) w)
    (pristine : Pristine (realm (target op)) 23 w) (hit : operand op q = some peer) :
    ∃ u, Entered strict (target op) w i q peer u ∧ w.extendsHeap u := by
  cases q with
  | fromValue =>
    rw [operand] at hit
    split at hit
    · next e => cases hit; exact ⟨_,.copy e,World.unchanged _⟩
    · cases hit
  | compare first x =>
    rw [operand] at hit
    split at hit
    · next e =>
      subst op
      obtain ⟨_,y,_,rfl,made,ext⟩ := make strict live (x := x) hit
      exact ⟨_,.compare rfl made,ext⟩
    · cases hit
  | member x =>
    rw [operand] at hit
    obtain ⟨_,g,hit⟩ := Exact.next hit
    have methods := enabled g
    have proto : (target op).op.proto = true := by
      rcases methods with h|h|h|h <;> subst op <;> rfl
    obtain ⟨_,y,_,rfl,made,ext⟩ := make strict live hit
    obtain ⟨_,_,args,more⟩ := actual i (pristine.more ext)
    exact ⟨_,.member proto made (made.ready.method (live.preserved ext) proto)
      args (TemporalInvalid.enters (made.ready.preserved more) _),World.append ext more⟩

end JsProof.Test262.TemporalZonePrototype
