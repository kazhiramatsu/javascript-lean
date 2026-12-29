import Test262TemporalDurationStringSlots

/-!
The method and, for instant-like results, the epoch getter live on the
same intrinsic prototype. Both remain available across all allocations.
The concrete witness distinguishes the receiver prototype from that of
any intermediate duration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

open IntrinsicOwn (HasSlot)

def epochFamily (f : Family) := f = .instant ∨ f = .zonedDateTime

structure Ambient (r : Realm) (s : Site) (w : World S) : Prop where
  live : Live r s w
  getter : epochFamily s.family →
    ∃ g, r.calls g = true ∧ HasSlot w.heap (r.prototype s.family)
      (key "epochNanoseconds") (TemporalGetter.field g)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

theorem Ambient.keep (h : Ambient r s w) (ext : w.extendsHeap t) : Ambient r s t := by
  refine ⟨h.live.preserved ext,?_⟩
  intro enabled
  obtain ⟨g,ok,node⟩ := h.getter enabled
  exact ⟨g,ok,TemporalBrand.keeps ext node⟩

namespace Example
open TemporalInvalid.Example (box ctor distinct)

def proto (s : Site) (f : Family) := if f = s.family then 4 else 9

def realm (s : Site) : Realm :=
  ⟨⟨0,1,2,3,proto s,5,fun i => i == 3 || i == 5 || i == 7 || i == 8⟩,6,7⟩

def base (s : Site) :=
  if s.family = .instant ∨ s.family = .zonedDateTime then
    (box s.op.name 5).put (key "epochNanoseconds") (TemporalGetter.field 8)
  else box s.op.name 5

def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{},{},ctor s,base s,{},box "constructor" 7,{},{},{}],()⟩,
    fun _ => none,0⟩

theorem method (s : Site) : (base s).own (key s.op.name) =
    some (.data (.object 5) true false true) := by
  have diff : key s.op.name ≠ key "epochNanoseconds" := by cases s.op <;> decide
  unfold base
  split
  · rw [Object.own_put_other _ diff]; exact Object.own_put _ _ _
  · exact Object.own_put _ _ _

theorem ambient (s : Site) : Ambient (realm s) s (world s) := by
  have slot : (realm s).prototype s.family = 4 := by
    change proto s _ = 4
    rw [proto,ite_eq_left rfl]
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,?_⟩
  · rw [slot]
    unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s.op)]
      rfl
  · rw [TemporalInvalid.holder,slot]
    cases h : s.op.proto with
    | true => exact ⟨base s,rfl,method s⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _
  · intro enabled
    rw [slot]
    refine ⟨8,rfl,base s,rfl,?_⟩
    unfold epochFamily at enabled
    rw [base,ite_eq_left enabled,Object.own_put]

end Example

end JsProof.Test262.TemporalDurationString
