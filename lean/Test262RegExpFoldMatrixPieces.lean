import Test262RegExpFoldMatrixSource

/-! Bounded pieces with opaque local proof certificates. Concatenation
takes place only between completed calls, including the trailing LF. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldMatrix
open Objects
open Values (Text Number)
open RegExpSimple (Edition fold)
open RegExpRunPlus (Matches Scalars Scalar pattern subject restored allocation)
open RegExpUnicode (units)
open StringScripts (World)
open RegExpUnicodeExec (initial primitive invoke invoked Invoked)
open RegExpSteps (ops)

def Block (n : Nat) (text : String) : Prop :=
  ∃ rows : List Row, rows.length = n ∧ Spelled rows text ∧ rows.all Row.valid = true

structure Piece where
  count : Nat
  value : String
  valid : Block count value

theorem leaf (rows : List Row) (n : Nat) (chunk : String)
    (size : rows.length = n) (ok : rows.all Row.valid = true)
    (spelled : lines rows = chunk) : Block n chunk :=
  ⟨rows,size,.literal spelled,ok⟩

theorem append (a : Block n left) (b : Block m right) :
    Block (n+m) (left ++ right) := by
  obtain ⟨xs,nx,cx,vx⟩ := a
  obtain ⟨ys,ny,cy,vy⟩ := b
  exact ⟨xs ++ ys,(by rw [List.length_append,nx,ny]),.pair cx cy,
    by rw [List.all_append,vx,vy];rfl⟩

def pair (a b : Piece) : Piece :=
  ⟨a.count+b.count,a.value ++ b.value,append a.valid b.valid⟩

structure Snapshot where
  generated : Bool
  body : Piece

def Snapshot.source (s : Snapshot) := beginning s.generated ++ s.body.value

def Snapshot.check (s : Snapshot) := decide (0 < s.body.count ∧ s.body.count ≤ 4096)

def Correct (text : String) : Prop :=
  ∃ generated entries rows, text = beginning generated ++ entries ∧
    Spelled rows entries ∧ 0 < rows.length ∧ rows.length ≤ 4096 ∧
      ∀ r ∈ rows, (∀ b ∈ r.note.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127) ∧
        Verified r

theorem correct {s : Snapshot} (ok : s.check = true) : Correct s.source := by
  obtain ⟨rows,count,slots,valid⟩ := s.body.valid
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  rw [← count] at lo hi
  refine ⟨s.generated,s.body.value,rows,rfl,slots,lo,hi,?_⟩
  intro r member
  have all := Bool.and_eq_true_iff.mp (each valid r member)
  exact ⟨harmless all.1,verified all.2⟩

end JsProof.Test262.RegExpFoldMatrix
