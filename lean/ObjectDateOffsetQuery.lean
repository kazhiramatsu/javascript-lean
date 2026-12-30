import ObjectDateTimeClip
import ObjectDateRead
import ObjectDateNumericWrite

/-! A single fresh Date(NaN), setTime and getTimezoneOffset under
the UTC host interpretation. Arbitrary heap history and cached
implementation state may precede the operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Dates.OffsetQuery
open Values (Number)
variable {S : Type}

def zero := Epoch.finite 0
def millis (n : Nat) := Epoch.finite (n : Int)
def stamp (n : Nat) := (millis n).value
def fresh (w : World S) (o : Object) := w.push o (some .invalid)
def endState (w : World S) (o : Object) (n : Nat) :=
  (fresh w o).put w.heap.nodes.length (millis n)

theorem valid {n : Nat} (small : n ≤ TimeClip.edge) : (millis n).Valid :=
  ⟨Int.le_trans (by decide : -limit ≤ 0) (Int.natCast_nonneg n),
    Int.ofNat_le.mpr small⟩

theorem representable {n : Nat} (small : n ≤ TimeClip.edge) :
    (millis n).safe = true ∧
    (Number.ofInt n).finiteUnits = some (false,n * 2^1074) ∧
    TimeClip.run (.ofInt n) = millis n := by
  have bound := Instant.safe (valid small)
  refine ⟨decide_eq_true bound,?_,TimeClip.exact (valid small)⟩
  rw [Number.int_exact bound,decide_eq_false (Int.not_lt_of_ge (Int.natCast_nonneg n))]
  rfl

theorem edited {n : Nat} (small : n ≤ TimeClip.edge) :
    edit .setTime .invalid [millis n] = some (.store (millis n)) := by
  have range : -limit ≤ (n : Int) ∧ (n : Int) ≤ limit := valid small
  have eq : Dates.exact n = true :=
    decide_eq_true ⟨Int.le_trans (by decide) range.1,Int.le_trans range.2 (by decide)⟩
  rw [millis,edit,ite_eq_left eq,Epoch.clip,ite_eq_left range]

theorem extends_old (w : World S) (o : Object) (n : Nat) :
    w.extendsHeap (endState w o n) := by
  obtain ⟨free,_,_,frame⟩ := w.pushed o (some .invalid)
  refine ⟨frame.1,fun j v node => ?_⟩
  have disjoint : j ≠ w.heap.nodes.length := by
    intro eq
    rw [eq,free] at node
    cases node
  obtain ⟨same,old⟩ := frame.2 j v node
  exact ⟨same,((fresh w o).put_other disjoint (millis n)).trans old⟩

structure Visit (o : Object) (n : Nat) (w : World S) (answer : Epoch) (t : World S) : Prop where
  init : Construct .invalid .invalid
  nan : TimeClip.run .nan = .invalid
  free : w.heap.node w.heap.nodes.length = none
  allocated : (fresh w o).heap.node w.heap.nodes.length = some o
  start : (fresh w o).internal w.heap.nodes.length = some .invalid
  clipped : TimeClip.run (.ofInt n) = millis n
  update : Update .setTime numeric (fresh w o) w.heap.nodes.length [stamp n]
    (.normal (millis n)) t
  after : t.internal w.heap.nodes.length = some (millis n)
  read : enter t (.object w.heap.nodes.length) [] (getter .offset) = some (.normal answer,t)
  offset : ReadUTC .offset (millis n) answer
  preserved : w.extendsHeap t

theorem visit (w : World S) (o : Object) (small : n ≤ TimeClip.edge) :
    Visit o n w zero (endState w o n) := by
  obtain ⟨free,allocated,start,_⟩ := w.pushed o (some .invalid)
  obtain ⟨safe,_,clipped⟩ := representable small
  have arity : Method.setTime.arity ≠ 0 := by decide
  have store : Update .setTime numeric (fresh w o) w.heap.nodes.length [stamp n]
      (.normal (millis n)) (endState w o n) :=
    .normal start arity (single arity (numeric_exact safe _)) (edited small)
  have seen := (fresh w o).put_here w.heap.nodes.length (millis n)
  exact ⟨.invalid,rfl,free,allocated,start,clipped,store,seen,
    (same_heap (m:=.offset) (out:=zero) seen rfl).1,.offset,extends_old ..⟩

theorem Visit.unique {w t : World S} (v : Visit o n w answer t) :
    answer = zero ∧ t = endState w o n := by
  have bound := TimeClip.valid (.ofInt n)
  rw [v.clipped] at bound
  have limits : -limit ≤ (n : Int) ∧ (n : Int) ≤ limit := bound
  have actual := visit w o (show n ≤ TimeClip.edge from Int.ofNat_le.mp limits.2)
  exact ⟨by cases v.offset; rfl,(v.update.unique actual.update).2⟩

theorem positive_zero : zero.value = .primitive (.number .posZero) ∧
    Number.sameValue .posZero .posZero = true ∧ Number.sameValue .negZero .posZero = false :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Dates.OffsetQuery
