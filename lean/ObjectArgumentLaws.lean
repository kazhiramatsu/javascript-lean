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

theorem Failed.excludes (bad : Failed ops h i budget error t) (other : Nat) :
    ¬ Collected ops h i other xs s := by
  intro yes
  have agree := unique (failed_iff.mpr bad) (collected_iff.mpr yes)
  cases error <;> cases agree

/-- Fuel up to a successful prefix cannot witness a later throw. -/
theorem PrefixReads.short {m : Nat} (seen : PrefixReads ops i h k m xs s)
    (range : m < n) (room : budget ≤ m) : walk ops i h k n budget = none := by
  induction seen generalizing n budget with
  | done =>
    obtain rfl := Nat.eq_zero_of_le_zero room
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ range)
    | succ => rfl
  | next hit _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ range)
    | succ n =>
      cases budget with
      | zero => rfl
      | succ fuel =>
        rw [walk_next hit,ih (Nat.lt_of_succ_lt_succ range) (Nat.le_of_succ_le_succ room)]
        rfl

/-- The first failing index fixes the exact cost even if length exceeds
    every available resource. No condition is imposed on later keys. -/
theorem stop_budget {m : Nat} {u : Heap S}
    (read : Measured ops h i n u) (seen : PrefixReads ops i u 0 m xs s)
    (range : m < n) (bad : ops.get s i (indexKey m) = some (failure error,t)) :
    provide ops budget h i = if m < budget then some (failure error,t) else none := by
  split
  · rename_i room
    rw [← Nat.zero_add m] at bad
    exact failed_iff.mpr (.inr (.inr ⟨n,u,read,m,xs,s,range,room,seen,bad⟩))
  · rename_i short
    have none := seen.short range (Nat.le_of_not_lt short)
    obtain ⟨x,v,len,hit,converted,rfl⟩ := read
    have ok : size ops h i = some (.normal len,u) :=
      chain_ok.mpr ⟨x,v,hit,converted⟩
    rw [provide,chain,ok]
    exact none

/-- A supported Get throwing at index m identifies the same first failure
    in every derivation, down to the payload and final heap. -/
theorem same_stop {m r p : Nat} {u v w z : Heap S} {ys : List Value} {other : Option Value}
    (read : Measured ops h i n u) (seen : PrefixReads ops i u 0 m xs s)
    (range : m < n) (bad : ops.get s i (indexKey m) = some (failure error,t))
    (read' : Measured ops h i p v) (seen' : PrefixReads ops i v 0 r ys w)
    (range' : r < p) (bad' : ops.get w i (indexKey r) = some (failure other,z)) :
    m = r ∧ error = other ∧ t = z := by
  have eq := fun b => (stop_budget (budget := b) read seen range bad).symm.trans
    (stop_budget read' seen' range' bad')
  have one := eq (r+1)
  rw [ite_eq_left (Nat.lt_succ_self r)] at one
  have two := eq (m+1)
  rw [ite_eq_left (Nat.lt_succ_self m)] at two
  split at one
  · rename_i le
    split at two
    · rename_i ge
      refine ⟨Nat.le_antisymm (Nat.le_of_lt_succ le) (Nat.le_of_lt_succ ge),?_⟩
      cases error <;> cases other <;> cases one <;> exact ⟨rfl,rfl⟩
    · cases two
  · cases one

theorem stop_before_call {m : Nat} {u : Heap S} {method : Method}
    {enabled : Heap S → ObjectId → Bool} {invoke : Invoke S} {target : ObjectId} {arg : Value}
    (on : enabled h target = true)
    (read : Measured ops h i n u) (seen : PrefixReads ops i u 0 m xs s)
    (range : m < n) (bad : ops.get s i (indexKey m) = some (failure error,t)) :
    applyWith method enabled ops budget invoke h (.object target) arg (.object i) =
      if m < budget then some (failure error,t) else none := by
  rw [dispatch on,stop_budget read seen range bad]
  split <;> cases error <;> rfl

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
