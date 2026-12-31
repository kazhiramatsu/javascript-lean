import Test262DateISOEdgeRead

/-! The four chunks can be reduced independently by the kernel. Their
meaning threads one growing heap and all earlier allocations through
the setter calls, date construction and exception handling. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateISOEdge
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open IntrinsicOwn (HasSlot)
set_option exponentiation.threshold 4096

def compared (n : Int) : Option Number → Bool
  | none => true
  | some a => (Number.ofInt n).sameValue a

def test : Option Group → Bool
  | none => true
  | some g =>
    match compute g.stamp with
    | none => false
    | some n => compared n g.expected && each n g.examples

def check (p : Program) :=
  test (some p.first) && test p.second && test p.third && test p.fourth

theorem compose {p : Program} (a : test (some p.first) = true) (b : test p.second = true)
    (c : test p.third = true) (d : test p.fourth = true) : check p = true := by
  rw [check,a,b,c,d]
  rfl

inductive Chunk : Option Group → World Unit → World Unit → Prop where
  | absent : Chunk none w w
  | used : Written g.stamp n w i t → compared n g.expected = true →
      Checks n t g.examples u → Chunk (some g) w u

theorem execute {g : Option Group} {w} (h : Ready w) (ok : test g = true) :
    ∃ u, Chunk g w u ∧ w.extendsHeap u ∧ Ready u := by
  cases g with
  | none => exact ⟨w,.absent,⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,h⟩
  | some group =>
    rw [test] at ok
    cases run : compute group.stamp with
    | none => rw [run] at ok; cases ok
    | some n =>
      rw [run] at ok
      change (compared n group.expected && each n group.examples) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨i,t,written,live⟩ := build h run
      obtain ⟨u,checks,ext,active⟩ := checked live ok.2
      exact ⟨u,.used written ok.1 checks,World.append written.preserved ext,active⟩

def Verified (p : Program) : Prop :=
  ∃ w t u v, Chunk (some p.first) initial w ∧ Chunk p.second w t ∧ Chunk p.third t u ∧
    Chunk p.fourth u v ∧ initial.extendsHeap v ∧ Ready v

theorem verified {p : Program} (h : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨w,a,first,start⟩ := execute ready h.1.1.1
  obtain ⟨t,b,second,next⟩ := execute start h.1.1.2
  obtain ⟨u,c,third,live⟩ := execute next h.1.2
  obtain ⟨v,d,fourth,finish⟩ := execute live h.2
  exact ⟨w,t,u,v,a,b,c,d,World.append first (World.append second (World.append third fourth)),finish⟩

end JsProof.Test262.DateISOEdge
