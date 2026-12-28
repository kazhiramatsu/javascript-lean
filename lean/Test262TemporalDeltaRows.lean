import Test262TemporalDeltaCall

/-!
Each callback makes two separate calls with the receiver and
argument reversed. The mode controls which receiver is used first.
The second invocation starts on the first invocation's resulting heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalDelta
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created Args Settings)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w t v z : World S} {r : Realm} {i j : ObjectId}
  {a b : Point} {m : Mode} {since hours strict : Bool}
open TemporalTypes (Available)
open TemporalRound (ValueBuilt ValueSeen)

def triple (x : Row) (y z : V) : List V := [.primitive (.text x.unit),y,z]

def write (r : Realm) (x : Row) (w : World S) (ref : V) (z : World S) :=
  ∃ y v t u k, ValueBuilt r w y v (.fields x.forward) ∧
    ValueBuilt r v t u (.fields x.backward) ∧
    TemporalTypes.Literal r u (triple x y t) k z ∧ ref = .object k

def seen (w : World S) (x : Row) (ref : V) :=
  ∃ k y t, ref = .object k ∧ Available w k 3 0 (triple x y t) ∧
    ValueSeen w y (.fields x.forward) ∧ ValueSeen w t (.fields x.backward)

theorem small {x xs} (ok : test since hours m a b x xs = true) :
    TemporalRound.Expect.small (.fields xs) = true := by
  obtain ⟨_,valid⟩ := correct ok
  exact decide_eq_true (Nat.le_trans valid.size.2 (show 10 ≤ Arrays.maxLength by decide))

theorem entries (r : Realm) {xs : List Row} (ok : xs.all (both since hours m a b) = true) :
    TemporalRound.Prepare (S := S) (write r) seen xs := by
  intro x mem w
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp ok x mem)
  obtain ⟨y,v,built,wv,showY⟩ := TemporalRound.value r w (small left)
  obtain ⟨t,u,other,vu,showT⟩ := TemporalRound.value r v (small right)
  have three : (triple x y t).length ≤ Arrays.maxLength := by change 3 ≤ _; decide
  obtain ⟨k,z,init,items,uz⟩ := TemporalTypes.literal r u three
  have wz := World.append wv (World.append vu uz)
  refine ⟨_,_,⟨y,v,t,u,k,built,other,init,rfl⟩,wz,?_⟩
  intro final after
  have next := World.append uz after
  exact ⟨k,y,t,rfl,items.later after,showY _ (World.append vu next),showT _ next⟩

def Two (strict since hours : Bool) (m : Mode) (r : Realm) (a b : Point)
    (i j : ObjectId) (x : Row) (w z : World S) :=
  ∃ v, Call strict since hours m r a b i j x.unit x.forward w v ∧
    Call strict since hours m r b a j i x.unit x.backward v z

def Iterate (strict since hours : Bool) (m : Mode) (r : Realm) (a b : Point)
    (i j : ObjectId) : TemporalInfinity.Step S Row :=
  if since then Two strict since hours m r b a j i
  else Two strict since hours m r a b i j

variable {x : Row}

theorem two (strict : Bool) (live : Live r (site a since) w) (clean : Clean r w)
    (pair : Pair r w a b i j) (pos : test since hours m a b x.unit x.forward = true)
    (neg : test since hours m b a x.unit x.backward = true) :
    ∃ z, Two strict since hours m r a b i j x w z ∧ w.extendsHeap z := by
  obtain ⟨t,first,wt⟩ := call strict live clean pair pos
  rw [pair.sites since] at live
  obtain ⟨z,second,tz⟩ := call strict (live.preserved wt) (clean.preserved wt)
    (pair.flip.more wt) neg
  exact ⟨_,⟨t,first,second⟩,World.append wt tz⟩

theorem iterate (strict : Bool) (live : Live r (site a since) w) (clean : Clean r w)
    (pair : Pair r w a b i j) (ok : both since hours m a b x = true) :
    ∃ z, Iterate strict since hours m r a b i j x w z ∧ w.extendsHeap z := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp ok
  cases since with
  | false => exact two (x := x) strict live clean pair pos neg
  | true =>
    rw [pair.sites true] at live
    exact two (x := x) strict live clean pair.flip pos neg

end JsProof.Test262.TemporalDelta
