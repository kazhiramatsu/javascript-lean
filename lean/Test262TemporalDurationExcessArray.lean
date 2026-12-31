import Test262TemporalDurationExcessPrepare

/-!
Create all operands before the first loop iteration. Later allocations preserve both the internal slots and the ability to reproduce each overflow.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

inductive Created (strict : Bool) (e : Env) :
    World S → List Term → List V → World S → Prop where
  | nil {start} : Created strict e start [] [] start
  | cons {start middle final term duration id xs vs} :
      Factory strict e start term duration id middle → Created strict e middle xs vs final →
      Created strict e start (term::xs) (.object id::vs) final

inductive Loaded (e : Env) (sub : Bool) (w : World S) : List Term → List V → Prop where
  | nil : Loaded e sub w [] []
  | cons {term duration id xs vs} :
      Stored e.base w id (.duration duration) → Repeatable sub term duration → Loaded e sub w xs vs →
      Loaded e sub w (term::xs) (.object id::vs)

variable {xs : List Term} {vs : List V}

theorem Loaded.keep (h : Loaded e sub w xs vs) (ext : w.extendsHeap t) :
    Loaded e sub t xs vs := by
  induction h with
  | nil => exact .nil
  | cons slot ok _ ih => exact .cons (slot.keep ext) ok ih

theorem create (strict : Bool) (ctx : Context e sub w)
    (ok : xs.all (repeatable sub) = true) :
    ∃ vs t, Created strict e w xs vs t ∧ Loaded e sub t xs vs ∧
      vs.length = xs.length ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,_,.nil,.nil,rfl,World.unchanged _⟩
  | cons head xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨a,run⟩ := complete ok.1
    obtain ⟨i,u,first,ext⟩ := factory strict ctx run.value
    obtain ⟨vs,t,tail,loaded,size,more⟩ := ih (ctx.keep ext) ok.2
    exact ⟨_,_,.cons first tail,.cons (first.output.keep more) run loaded,congrArg Nat.succ size,
      World.append ext more⟩

def Visit (strict : Bool) (e : Env) (sub : Bool) (w : World S) (x : Term) (i : ObjectId)
    (t : World S) :=
  ∃ a k u, Operand x a ∧ Prepare strict e w i a sub k u ∧
    Invoke strict e.base u i k a (adjust sub a) sub .addition t

theorem visit (strict : Bool) (ctx : Context e sub w)
    (slot : Stored e.base w i (.duration a)) (ok : Repeatable sub x a) :
    ∃ t, Visit strict e sub w x i t ∧ w.extendsHeap t := by
  obtain ⟨k,u,start,right,wu⟩ := prepare strict ctx slot ok
  obtain ⟨t,call,ut⟩ := invoke strict (ctx.keep wu) (slot.keep wu) right ok.sign ok.overflow
  exact ⟨_,⟨_,_,_,ok.value,start,call⟩,World.append wu ut⟩

end JsProof.Test262.TemporalDurationExcess
