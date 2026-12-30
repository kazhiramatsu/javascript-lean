import Test262TemporalPartialAccessClock

/-!
Evaluate array elements left to right. Each result is a fresh object. Keeping
their ids pairwise distinct permits destructive updates during iteration.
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

variable {ids : List ObjectId} {xs : List Source}

def EligibleList (r : Realm) (base w : World S) (ids : List ObjectId) : Prop :=
  ids.Nodup ∧ ∀ j ∈ ids, base.heap.node j = none ∧ Eligible r w j

theorem EligibleList.more (live : EligibleList r base w ids) (ext : w.extendsHeap t) :
    EligibleList r base t ids := by
  refine ⟨live.1,?_⟩
  intro j hit
  obtain ⟨fresh,f,no,ready⟩ := live.2 j hit
  exact ⟨fresh,f,no,ready.preserved ext⟩

theorem EligibleList.tail (live : EligibleList r base w (i::ids)) (frame : Outside w i t) :
    EligibleList r base t ids := by
  obtain ⟨distinct,noRepeat⟩ := List.nodup_cons.mp live.1
  refine ⟨noRepeat,?_⟩
  intro j hit
  obtain ⟨fresh,f,no,ready⟩ := live.2 j (.tail _ hit)
  exact ⟨fresh,f,no,frame.keep (by intro same; subst j; exact distinct hit) ready⟩

theorem missing (ext : w.extendsHeap t) (fresh : t.heap.node i = none) :
    w.heap.node i = none := by
  cases seen : w.heap.node i with
  | none => rfl
  | some o =>
    have eq := (ext.2 i o seen).1
    rw [fresh] at eq
    cases eq

theorem EligibleList.cons (tail : EligibleList r u t ids) (ext : w.extendsHeap u)
    (more : u.extendsHeap t) (fresh : w.heap.node i = none) (good : Eligible r u i) :
    EligibleList r w t (i::ids) := by
  obtain ⟨g,no,ready⟩ := good
  refine ⟨List.nodup_cons.mpr ⟨?_,tail.1⟩,?_⟩
  · intro dup
    obtain ⟨_,_,_,_,node⟩ := ready
    rw [(tail.2 i dup).1] at node
    cases node
  intro j hit
  rcases List.mem_cons.mp hit with rfl|mem
  · exact ⟨fresh,g,no,ready.preserved more⟩
  · obtain ⟨absent,known⟩ := tail.2 j mem
    exact ⟨missing ext absent,known⟩

abbrev Clock := Nat → Now.Civil

inductive Gather (strict : Bool) (r : Realm) (clock : Clock) :
    Nat → World S → List Source → List ObjectId → World S → Prop
  | done {w n} : Gather strict r clock n w [] [] w
  | more {w u t n s xs j js} : Invocation strict r w (clock n) j u s →
      Gather strict r clock (n+1) u xs js t →
      Gather strict r clock n w (s::xs) (j::js) t

theorem gather (strict : Bool) (h : Live r e w) (clock : Clock) (n : Nat)
    (ok : xs.all Source.allowed = true) :
    ∃ ids t, Gather strict r clock n w xs ids t ∧ ids.length = xs.length ∧
      EligibleList r w t ids ∧ w.extendsHeap t := by
  induction xs generalizing n w with
  | nil => exact ⟨[],_,.done,rfl,⟨.nil,by intro _ hit; cases hit⟩,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨j,u,read,fresh,good,wu⟩ := invoke strict h (clock n) ok.1
    obtain ⟨js,t,rest,size,tail,ut⟩ := ih (h.more wu) (n+1) ok.2
    exact ⟨_,_,.more read rest,congrArg Nat.succ size,tail.cons wu ut fresh good,World.append wu ut⟩

end JsProof.Test262.TemporalPartialAccess
