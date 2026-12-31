import Test262TemporalPartialAccessArray

/-!
The iterator re-reads the length, obtains the original reference, defines both
accessors, catches TypeError and continues until the last length read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalPartial (Member Call site)
variable {ids : List ObjectId} {n pos : Nat}

/-- A pulled value is mutated in place and passed to the arrow. -/
def Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (receiver : ObjectId)
    (x : V) (w t : World S) :=
  ∃ j f u, x = .object j ∧ Ready r w f j ∧ excluded f = true ∧ Changed r w f j u ∧
    Member r .dateTime receiver u ∧ Call strict r e .dateTime receiver x u t

theorem walk (strict : Bool) (h : Home r e .dateTime base) (obj : Ready r base .dateTime i)
    (bw : base.extendsHeap w) (items : EligibleList r base w ids) (array : Dense w a n pos ids) :
    ∃ t, TemporalTypes.Walk (Body strict r e i) a n w pos (values ids) t ∧
      base.extendsHeap t := by
  induction ids generalizing w pos with
  | nil =>
    have done : pos = n := array.1
    subst pos
    exact ⟨_,.done array.length,bw⟩
  | cons j ids ih =>
    obtain ⟨fresh,f,no,known⟩ := items.2 j (.head _)
    obtain ⟨u,changed⟩ := define known
    have bu := changed.frame.before fresh bw
    have live := h.more bu
    have receiver := obj.preserved bu
    obtain ⟨v,thrown,uv⟩ := TemporalTypes.caught live.global .type
    have step : Body strict r e i (.object j) w v :=
      ⟨j,f,u,rfl,known,no,changed,TemporalPartial.member live receiver,
        live.global.site.resolved strict,live.global.site.callable,
        TemporalInvalid.enters (s := site .dateTime) receiver _,changed.reject no,thrown,uv⟩
    have lt : pos < n := by
      rw [← array.1]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    obtain ⟨t,rest,bt⟩ := ih (World.append bu uv)
      ((items.tail changed.frame).more uv) (array.next changed.frame uv)
    exact ⟨_,.more array.length lt array.head step rest,bt⟩

end JsProof.Test262.TemporalPartialAccess
