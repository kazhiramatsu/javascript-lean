import Test262TemporalDurationLimitSource

/-!
Evaluate the full array literal before starting iteration. Each pair
holds both the actual object or string and its description. Keep a
connection between those elements and their source after arbitrary
further allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

def label (row : Row) : V := .primitive (.text row.description)

inductive Pair (r : Realm) (fn : ObjectId) (w : World S) (row : Row) :
    V → World S → Prop where
  | made {x j u t} : TemporalDurationReject.Evaluate r fn w row.arg.input x u →
      Literal r u [x,label row] j t → Pair r fn w row (.object j) t

def Unpack (r : Realm) (fn : ObjectId) (w : World S) (row : Row) (v : V) :=
  ∃ x j, v = .object j ∧ Prepared r fn w row.arg.input x ∧
    Available w j 2 0 [x,label row]

variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {arg : Source} {v : V} {row : Row} {ys : List Row}

theorem pair (r : Realm) (fn : ObjectId) (w : World S) (row : Row) :
    ∃ v t, Pair r fn w row v t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Unpack r fn u row v := by
  obtain ⟨x,u,made,ready,ext⟩ := TemporalDurationReject.evaluate r fn w row.arg.input
  have small : [x,label row].length ≤ Arrays.maxLength := by change 2 ≤ Arrays.maxLength; decide
  obtain ⟨j,t,put,found,more⟩ := TemporalTypes.literal r u small
  exact ⟨_,_,.made made put,World.append ext more,
    fun _ e => ⟨x,j,rfl,ready.later (World.append more e),found.later e⟩⟩

inductive Pairs (r : Realm) (fn : ObjectId) :
    World S → List Row → List V → World S → Prop where
  | nil {z} : Pairs r fn z [] [] z
  | more {row v ys vs a b c} : Pair r fn a row v b → Pairs r fn b ys vs c →
      Pairs r fn a (row::ys) (v::vs) c

inductive Loaded (r : Realm) (fn : ObjectId) (w : World S) : List Row → List V → Prop where
  | nil : Loaded r fn w [] []
  | more {row v ys vs} : Unpack r fn w row v → Loaded r fn w ys vs →
      Loaded r fn w (row::ys) (v::vs)

theorem pairs (r : Realm) (fn : ObjectId) (w : World S) (ys : List Row) :
    ∃ vs t, Pairs r fn w ys vs t ∧ vs.length = ys.length ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Loaded r fn u ys vs := by
  induction ys generalizing w with
  | nil => exact ⟨[],_,.nil,rfl,World.unchanged _,fun _ _ => .nil⟩
  | cons row ys ih =>
    obtain ⟨v,u,put,ext,first⟩ := pair r fn w row
    obtain ⟨vs,t,next,size,more,rest⟩ := ih u
    exact ⟨_,_,.more put next,congrArg Nat.succ size,World.append ext more,
      fun _ e => .more (first _ (World.append more e)) (rest _ e)⟩

structure Destructure (w : World S) (j : ObjectId) (x y : V) : Prop where
  length : IntrinsicOwn.Reads w.heap j Assign.lengthKey (.primitive (.number (.ofNat 2)))
  arg : IntrinsicOwn.Reads w.heap j (Assign.indexKey 0) x
  description : IntrinsicOwn.Reads w.heap j (Assign.indexKey 1) y

theorem destructure {x y} (items : Available w j 2 0 [x,y]) : Destructure w j x y := by
  obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
  exact ⟨len,get 0 _ rfl,get 1 _ rfl⟩

end JsProof.Test262.TemporalDurationLimit
