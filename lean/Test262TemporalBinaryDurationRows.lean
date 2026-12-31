import Test262TemporalBinaryDurationPerform

/-!
Allocate nested two- and three-element arrays. Each iteration reads the retained argument, any expected string and the description from their own data properties.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)

def label (row : Row) : V := .primitive (.text row.description)

def elements (row : Row) (x : V) : List V :=
  match row.expect with
  | none => [x,label row]
  | some s => [x,.primitive (.text s),label row]

inductive Pair (r : Realm) (fn : ObjectId) (w : World S) (row : Row) :
    V → World S → Prop where
  | made {x j u t} : TemporalDurationReject.Evaluate r fn w (input row.arg) x u →
      TemporalTypes.Literal r u (elements row x) j t → Pair r fn w row (.object j) t

def Unpack (r : Realm) (fn : ObjectId) (w : World S) (row : Row) (v : V) :=
  ∃ x j, v = .object j ∧ Prepared r fn w (input row.arg) x ∧
    Available w j (elements row x).length 0 (elements row x)

theorem pair (r : Realm) (fn : ObjectId) (w : World S) (row : Row) :
    ∃ v t, Pair r fn w row v t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Unpack r fn u row v := by
  obtain ⟨x,u,made,ready,ext⟩ := TemporalDurationReject.evaluate r fn w (input row.arg)
  have small : (elements row x).length ≤ Arrays.maxLength := by
    unfold elements
    cases row.expect <;> simp only [List.length_cons,List.length_nil] <;> decide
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


variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {v x : V} {row : Row} {ys : List Row} {m : Method} {strict : Bool}

def Destructure (w : World S) (j : ObjectId) (row : Row) (x : V) :=
  let xs := elements row x
  IntrinsicOwn.Reads w.heap j Assign.lengthKey (.primitive (.number (.ofNat xs.length))) ∧
    ∀ k v, Arrays.slot (xs.map some) k = some v → IntrinsicOwn.Reads w.heap j (Assign.indexKey k) v

theorem destructure (items : Available w j (elements row x).length 0 (elements row x)) :
    Destructure w j row x := by
  obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
  refine ⟨len,fun k v hit => ?_⟩
  have read := get k v hit
  rw [Nat.zero_add] at read
  exact read

end JsProof.Test262.TemporalBinaryDuration
