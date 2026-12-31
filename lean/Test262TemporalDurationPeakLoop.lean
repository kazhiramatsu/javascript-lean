import Test262TemporalDurationPeakVisit

/-!
Allocate both levels of the table, then read the length and each index in the heap left by the previous iteration. The terminal read is part of the trace.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool} {src : Source} {vs : List V}

inductive Loop (strict : Bool) (e : Env) (m : Mode) (i : ObjectId) (neg : Bool) (a n : Nat) :
    World S → Nat → List Row → List V → World S → Prop where
  | done {nextz} : IntrinsicOwn.Reads nextz.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict e m i neg a n nextz n [] [] nextz
  | more {nextz nextb nextc off nexty rows nextx xs} :
      IntrinsicOwn.Reads nextz.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      off < n → IntrinsicOwn.Reads nextz.heap a (Assign.indexKey off) nextx →
      Visit strict e m i neg nexty nextx nextz nextb → Loop strict e m i neg a n nextb (off+1) rows xs nextc →
      Loop strict e m i neg a n nextz off (nexty::rows) (nextx::xs) nextc

theorem loop (strict : Bool) {vs a n off} (h : Active e m i w)
    (items : Available w a n off vs) (loaded : Loaded e.base e.objectFn w ys vs)
    (ok : ys.all (accepts m neg) = true) :
    ∃ t, Loop strict e m i neg a n w off ys vs t ∧ w.extendsHeap t := by
  induction ys generalizing vs w off with
  | nil =>
    cases loaded
    have done : off = n := items.1
    rw [done]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row ys ih =>
    cases loaded with
    | @more _ _ _ xs one rest =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      obtain ⟨u,head,ext⟩ := visit strict h one ok.1
      obtain ⟨t,tail,more⟩ := ih (h.keep ext) (items.next ext) (rest.later ext) ok.2
      have lt : off < n := by
        have size : off + (xs.length+1) = n := items.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more len lt (get 0 _ rfl) head tail,World.append ext more⟩

def table (m : Mode) (neg : Bool) (ys : List Row) :=
  decide (0 < ys.length ∧ ys.length ≤ 16 ∧ ys.length ≤ Arrays.maxLength) && ys.all (accepts m neg)

def Ran (strict : Bool) (e : Env) (m : Mode) (i : ObjectId) (neg : Bool)
    (name : String) (ys : List Row) (w t : World S) :=
  ∃ vs z a b, Pairs e.base e.objectFn w ys vs z ∧ TemporalTypes.Literal e.base z vs a b ∧
    Bound strict name (.object a) ∧ Loop strict e m i neg a vs.length b 0 ys vs t

theorem ran (strict : Bool) (name : String) (h : Active e m i w)
    (ok : table m neg ys = true) :
    ∃ t, Ran strict e m i neg name ys w t ∧ w.extendsHeap t := by
  obtain ⟨size,go⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,small⟩ := of_decide_eq_true size
  obtain ⟨vs,z,made,len,wz,loaded⟩ := TemporalDurationLimit.pairs e.base e.objectFn w ys
  have limit : vs.length ≤ Arrays.maxLength := len.symm ▸ small
  obtain ⟨a,b,lit,items,zb⟩ := TemporalTypes.literal e.base z limit
  have wb := World.append wz zb
  obtain ⟨t,run,bt⟩ := loop strict (h.keep wb) items (loaded _ zb) go
  exact ⟨t,⟨vs,z,a,b,made,lit,bound _ _ _,run⟩,World.append wb bt⟩

end JsProof.Test262.TemporalDurationPeak
