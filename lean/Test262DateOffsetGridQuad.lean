import Test262DateOffsetGridPurge

/-! Read all four dates before making any comparison. The outer
interval is half-open and the three inner loops each use the full
timestamp array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)
open Dates.VisitLoop (Then)
variable {S : Type}

def assertion (i : Nat) : Action S := fun w t d c =>
  Compared i ∧ w = t ∧ d = 0 ∧ c = 1

theorem assertion_exact (hi : i < size) :
    Exact (S:=S) (assertion i) 0 1 := by
  refine ⟨fun w => ⟨w,compared hi,rfl,rfl,rfl⟩,?_⟩
  intro w t d c run
  obtain ⟨_,rfl,x,y⟩ := run
  exact ⟨x,y,World.refl _⟩

def cell (o : Object) (i j k m : Nat) : Action S :=
  Then (purge o i)
    (Then (observe o [timestamp i,timestamp j,timestamp k,timestamp m])
      (Then (assertion i) (Then (assertion j) (Then (assertion k) (assertion m)))))

theorem cell_exact (o : Object)
    (hi : i < size) (hj : j < size) (hk : k < size) (hm : m < size) :
    Exact (S:=S) (cell o i j k m) 10 4 := by
  have data := measured (S:=S) o (bounded_cons (selected hi).2.1
    (bounded_cons (selected hj).2.1 (bounded_cons (selected hk).2.1
      (bounded_cons (selected hm).2.1 (xs:=[]) (by intro _ h;cases h)))))
  have checks := (assertion_exact (S:=S) hi).then_do
    ((assertion_exact hj).then_do ((assertion_exact hk).then_do (assertion_exact hm)))
  exact (purge_exact o hi).then_do (data.then_do checks)

def line (o : Object) (i j k : Nat) : Action S := Loop (cell o i j k) 0 size
def plane (o : Object) (i j : Nat) : Action S := Loop (line o i j) 0 size
def slab (o : Object) (i : Nat) : Action S := Loop (plane o i) 0 size
def partition (o : Object) (lo count : Nat) : Action S := Loop (slab o) lo count

def cost (count unit : Nat) := count * (size * (size * (size * unit)))

theorem block_exact (o : Object) (fit : lo + count ≤ size) :
    Exact (S:=S) (partition o lo count) (cost count 10) (cost count 4) := by
  apply VisitLoop.loop
  intro i _ hi
  apply VisitLoop.loop
  intro j _ hj
  apply VisitLoop.loop
  intro k _ hk
  apply VisitLoop.loop
  intro m _ hm
  rw [Nat.zero_add] at hj hk hm
  exact cell_exact o (Nat.lt_of_lt_of_le hi fit) hj hk hm

theorem reached_full {body : Nat → Action S} (run : Loop body 0 size w t d c)
    (hi : i < size) : ∃ a b x y, body i a b x y :=
  VisitLoop.reached run (Nat.zero_le _) (by rw [Nat.zero_add];exact hi)

theorem each {o : Object} {w t : World S}
    (run : partition o lo count w t d c) (fit : lo + count ≤ size)
    (lower : lo ≤ i) (upper : i < lo + count)
    (hj : j < size) (hk : k < size) (hm : m < size) :
    ∃ a b : World S, cell o i j k m a b 10 4 := by
  obtain ⟨_,_,_,_,stepI⟩ := VisitLoop.reached run lower upper
  obtain ⟨_,_,_,_,stepJ⟩ := reached_full stepI hj
  obtain ⟨_,_,_,_,stepK⟩ := reached_full stepJ hk
  obtain ⟨a,b,x,y,last⟩ := reached_full stepK hm
  obtain ⟨rfl,rfl,_⟩ := (cell_exact o (Nat.lt_of_lt_of_le upper fit) hj hk hm).bounded last
  exact ⟨a,b,last⟩

end JsProof.Test262.DateOffsetGrid
