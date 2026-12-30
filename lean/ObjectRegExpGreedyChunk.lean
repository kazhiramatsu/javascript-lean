import ObjectRegExpGreedyTail

/-! A finite literal prefix followed by a concrete repetition and an
optional line terminator with an arbitrary suffix. The search result
is certified without forcing the repeated UTF-16 buffer. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGreedyTail
open Values (Text)
open RegExpCore (initial Repeat Class Hit character character_forward)
open RegExpContext (Rule Tried)

def copies (s : Text) : Nat → Text
  | 0 => []
  | n+1 => s ++ copies s n

theorem width (s : Text) (n : Nat) : (copies s n).length = s.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem each (s : Text) (n : Nat) (p : Nat → Bool) (ok : s.all p = true) :
    (copies s n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.all_append,ok,ih];rfl

structure Chunk where
  first : Nat
  prefixUnits : Text
  block : Text
  count : Nat
  tail : Text
  deriving Lean.ToExpr



def Chunk.middle (x : Chunk) := x.prefixUnits ++ copies x.block x.count
def Chunk.text (x : Chunk) := x.first :: (x.middle ++ x.tail)
def Chunk.size (x : Chunk) := 1 + (x.prefixUnits.length + x.block.length*x.count)
def Chunk.answer (x : Chunk) : Hit := ⟨initial 0 x.text,initial x.size x.tail⟩

def utf16 (n : Nat) := decide (n < 65536)

def Chunk.complete (x : Chunk) := decide (x.count ≤ ArraySearch.limit ∧ x.size+x.tail.length ≤ ArraySearch.limit)
  && utf16 x.first && x.prefixUnits.all utf16 && x.block.all utf16 && x.tail.all utf16

def Chunk.ready (p : Class) (x : Chunk) :=
  p.accepts false x.first && x.prefixUnits.all dot && x.block.all dot && stops x.tail

open Chunk
theorem Chunk.sized (x : Chunk) : x.text.length = x.size+x.tail.length := by
  rw [text,List.length_cons,List.length_append,middle,List.length_append,width,size]
  rw [Nat.add_assoc 1,Nat.add_comm 1]

variable {p : Class} {x : Chunk}

theorem Chunk.valid (ok : x.complete = true) :
    x.count ≤ ArraySearch.limit ∧ Strings.allowed x.text = true := by
  simp only [complete,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine ⟨a,Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true ?_⟩⟩
  · change x.text.all utf16 = true
    rw [text,List.all_cons,List.all_append,middle,List.all_append,each _ _ _ e,c,d,f]
    rfl
  · rw [sized];exact b

theorem Chunk.match_found (g y : Bool) (ok : x.ready p = true) :
    (rule p g y).Selected x.text (.ofNat 0) (some x.answer) := by
  simp only [ready,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨c,a⟩,b⟩,t⟩ := ok
  have good : x.middle.all dot = true := by
    rw [middle,List.all_append,a,each _ _ _ b];rfl
  have h := selected g y _ _ _ c good t
  have n : 1+x.middle.length = x.size := by rw [middle,List.length_append,width];rfl
  rw [n] at h
  exact h

theorem Chunk.supported (g y : Bool) (p : Class) (ok : x.complete = true) :
    RegExpCore.supported (rule p g y).header x.text = true := by
  have n := (of_decide_eq_true (Bool.and_eq_true_iff.mp (valid ok).2).2)
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ⟨n,show 0 < Arrays.maxLength from by decide⟩, rfl⟩

end JsProof.Objects.RegExpGreedyTail
