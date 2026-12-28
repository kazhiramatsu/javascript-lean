import ObjectArgumentOrdinary

/-!
Budget independence and short-circuiting. If collection fits one
budget, any larger budget observes precisely the same completion and heap.
These results do not require the target to return normally.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type} {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}
variable {b c : Nat} {out : Outcome S (List Value)}

theorem Collected.weaken (ok : Collected ops h i b xs t) (room : b ≤ c) :
    Collected ops h i c xs t := by
  obtain ⟨n,u,read,bound,seen⟩ := ok
  exact ⟨n,u,read,Nat.le_trans bound room,seen⟩

theorem Failed.weaken (bad : Failed ops h i b error t) (room : b ≤ c) :
    Failed ops h i c error t := by
  rcases bad with bad | bad | ⟨a,r,ok,m,vs,w,range,free,rest,hit⟩
  · exact .inl bad
  · exact .inr (.inl bad)
  exact .inr (.inr ⟨a,r,ok,m,vs,w,range,Nat.lt_of_lt_of_le free room,rest,hit⟩)

theorem weaken (ok : provide ops b h i = some out) (room : b ≤ c) :
    provide ops c h i = some out := by
  obtain ⟨tag,u⟩ := out
  cases tag with
  | normal vs => exact collected_iff.mpr ((collected_iff.mp ok).weaken room)
  | typeError =>
    exact (failed_iff (error := none)).mpr (((failed_iff (error := none)).mp ok).weaken room)
  | throwValue e =>
    exact (failed_iff (error := some e)).mpr (((failed_iff (error := some e)).mp ok).weaken room)

theorem unique {other : Outcome S (List Value)}
    (first : provide ops b h i = some out) (second : provide ops c h i = some other) :
    out = other :=
  Option.some.inj ((weaken first (Nat.le_max_left _ c)).symm.trans
    (weaken second (Nat.le_max_right b _)))

theorem exact_budget (ok : Collected ops h i b xs t) :
    provide ops c h i = some (.normal xs,t) ↔ xs.length ≤ c := by
  refine ⟨fun eq => (collected_iff.mp eq).measured.1,?_⟩
  obtain ⟨n,u,read,_,seen⟩ := ok
  rw [seen.length]
  exact fun room => collected_iff.mpr ⟨n,u,read,room,seen⟩

theorem cannot_skip (ok : Collected ops h i b xs t) (short : c < xs.length) :
    provide ops c h i = none := by
  cases result : provide ops c h i with
  | none => rfl
  | some pair =>
    have agree := unique result (collected_iff.mpr ok)
    rw [agree] at result
    exact False.elim (Nat.not_le_of_lt short ((exact_budget ok).mp result))

theorem stops_after_getter {call : Calls S} {codec : Strings.Ops S} {g : ObjectId}
    {d : Option ObjectId} {e a : Bool} {owner : ObjectId} {m : Method}
    {enabled : Heap S → ObjectId → Bool} {invoke : Invoke S} {target : ObjectId} {arg : Value}
    (on : enabled h target = true)
    (seen : Search h i lengthKey h.nodes.length
      (some ⟨owner,.accessor (some g) d e a⟩))
    (throws : call g (.object i) [] h = (failure error,t)) :
    applyWith m enabled (ordinary call codec) budget invoke h (.object target) arg (.object i) =
      some (failure error,t) := by
  apply Failed.noCall _ on
  left
  apply ordinary_get.mpr
  exact ⟨_,seen,throws ▸ Read.getter⟩

end JsProof.Objects.FunctionDispatch.Effects
