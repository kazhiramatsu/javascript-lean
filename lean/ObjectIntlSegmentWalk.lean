import ObjectIntlSegments

/-!
ECMA-402 (2026) §§19.5–19.8. Any implementation can supply its own
sequence of nonempty UTF-16 spans. A cursor caches the unconsumed suffix
and the next code-unit index. Each iterator receives its own cursor, while
containing reads the original partition. A span carries a word-like flag
that can be observed only at word granularity. We project fresh ordinary
data objects to fields in creation order and do not model identity here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SegmentWalk
open Values

inductive Granularity where
  | grapheme | word | sentence
  deriving Repr, Lean.ToExpr, DecidableEq

structure Piece where
  first : Nat
  more : Text
  like : Bool

def Piece.text (p : Piece) : Text := p.first :: p.more

def flatten : List Piece → Text
  | [] => []
  | p::ps => p.text ++ flatten ps

structure Entry where
  segment : Text
  index : Nat
  input : Text
  isWordLike : Option Bool

def Entry.names (e : Entry) : List String :=
  ["segment","index","input"] ++ if e.isWordLike.isSome then ["isWordLike"] else []

def make (g : Granularity) (s : Text) (i : Nat) (p : Piece) : Entry :=
  ⟨p.text,i,s,if g = .word then some p.like else none⟩

structure Cursor where
  index : Nat
  rest : List Piece

def start (ps : List Piece) : Cursor := ⟨0,ps⟩

def next (g : Granularity) (s : Text) : Cursor → Option Entry × Cursor
  | ⟨i,[]⟩ => (none,⟨i,[]⟩)
  | ⟨i,p::ps⟩ => (some (make g s i p),⟨i + p.text.length,ps⟩)

theorem done (g : Granularity) (s : Text) (i : Nat) :
    next g s ⟨i,[]⟩ = (none,⟨i,[]⟩) := rfl

theorem advances {g s c d e} (h : next g s c = (some e,d)) : c.index < d.index := by
  rcases c with ⟨i,_|⟨⟨u,t,b⟩,ps⟩⟩
  · cases h
  · cases h
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)

/-- Successful iteration records every next() result and the final done. -/
inductive Drain (g : Granularity) (s : Text) : Cursor → List Entry → Cursor → Prop
  | done {c} : next g s c = (none,c) → Drain g s c [] c
  | more {c e d es z} : next g s c = (some e,d) → Drain g s d es z → Drain g s c (e::es) z

def run (g : Granularity) (s : Text) (i : Nat) : List Piece → List Entry
  | [] => []
  | p::ps => make g s i p :: run g s (i+p.text.length) ps

theorem drained (g s i ps) : Drain g s ⟨i,ps⟩ (run g s i ps) ⟨i+(flatten ps).length,[]⟩ := by
  induction ps generalizing i with
  | nil => exact .done rfl
  | cons p ps ih =>
    rw [flatten,List.length_append,← Nat.add_assoc]
    exact .more (e := make g s i p) (d := ⟨i+p.text.length,ps⟩) rfl (ih _)

theorem unique {g s c es z} (h : Drain g s c es z) : es = run g s c.index c.rest := by
  induction h with
  | @done c step =>
    rcases c with ⟨_,_|⟨_,_⟩⟩
    · rfl
    · cases step
  | @more c e d es z step _ ih =>
    rcases c with ⟨_,_|⟨_,_⟩⟩
    · cases step
    · cases step
      rw [ih]
      rfl

def join : List Entry → Text
  | [] => []
  | e::es => e.segment ++ join es

theorem reconstruction (g s i ps) : join (run g s i ps) = flatten ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => rw [run,join,ih]; rfl

/-- Locate [before n, after n) without consulting or changing a cursor. -/
def containing (g : Granularity) (s : Text) (n i : Nat) : List Piece → Option Entry
  | [] => none
  | p::ps => if n < i then none else
      if n < i + p.text.length then some (make g s i p)
      else containing g s n (i+p.text.length) ps

theorem found (g s n i ps) (lo : i ≤ n) (hi : n < i + (flatten ps).length) :
    ∃ e, containing g s n i ps = some e ∧ e ∈ run g s i ps ∧
         e.index ≤ n ∧ n < e.index + e.segment.length := by
  induction ps generalizing i with
  | nil => exact (Nat.not_lt_of_ge lo hi).elim
  | cons p ps ih =>
    rw [containing,ite_eq_right (Nat.not_lt_of_ge lo)]
    by_cases h : n < i + p.text.length
    · rw [ite_eq_left h]
      exact ⟨_,rfl,List.Mem.head _,lo,h⟩
    · rw [ite_eq_right h]
      rw [flatten,List.length_append,← Nat.add_assoc] at hi
      obtain ⟨e,eq,mem,a,b⟩ := ih _ (Nat.le_of_not_lt h) hi
      exact ⟨e,eq,List.Mem.tail _ mem,a,b⟩

/-- A single segment is a nonempty slice with stable input, key order,
    and exactly the optional fourth Boolean dictated by granularity. -/
def Describes (g : Granularity) (s : Text) (e : Entry) : Prop :=
  e.input = s ∧ 0 < e.segment.length ∧ e.index < s.length ∧
  e.index + e.segment.length ≤ s.length ∧
  (s.drop e.index).take e.segment.length = e.segment ∧
  (match g with
   | .word => ∃ b, e.isWordLike = some b ∧
       e.names = ["segment","index","input","isWordLike"]
   | _ => e.isWordLike = none ∧ e.names = ["segment","index","input"])

private theorem shape (g : Granularity) (s : Text) (p : Piece) (ps : List Piece)
    (pre : Text) (eq : s = pre ++ flatten (p::ps)) : Describes g s (make g s pre.length p) := by
  refine ⟨rfl,Nat.zero_lt_succ _,?_,?_,?_,?_⟩
  · change pre.length < s.length
    rw [eq, List.length_append]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  · change pre.length + p.text.length ≤ s.length
    rw [eq,List.length_append,flatten,List.length_append]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  · change (s.drop pre.length).take p.text.length = p.text
    rw [eq,List.drop_left,flatten,List.take_left]
  · cases g with
    | grapheme | sentence => exact ⟨rfl,rfl⟩
    | word => exact ⟨p.like,rfl,rfl⟩

theorem described (g s ps pre) (eq : s = pre ++ flatten ps) {e}
    (mem : e ∈ run g s pre.length ps) : Describes g s e := by
  induction ps generalizing pre with
  | nil => cases mem
  | cons p ps ih =>
    rw [run] at mem
    cases mem with
    | head => exact shape g s p ps pre eq
    | tail _ h =>
      apply ih (pre ++ p.text)
      · rw [eq,flatten,List.append_assoc]
      · rw [List.length_append]; exact h

def Correct (g : Granularity) (s : Text) (ps : List Piece) : Prop :=
  Drain g s (start ps) (run g s 0 ps) ⟨s.length,[]⟩ ∧
  join (run g s 0 ps) = s ∧
  (∀ e, e ∈ run g s 0 ps → Describes g s e) ∧
  (∀ n, n < s.length → ∃ e, containing g s n 0 ps = some e ∧
    Describes g s e ∧ e.index ≤ n ∧ n < e.index + e.segment.length)

theorem correct (g s ps) (eq : s = flatten ps) : Correct g s ps := by
  have prop := fun e (h : e ∈ run g s 0 ps) => described g s ps [] eq h
  refine ⟨?_,(reconstruction g s 0 ps).trans eq.symm,prop,?_⟩
  · have h := drained g s 0 ps
    rw [Nat.zero_add,← eq] at h
    exact h
  · intro n h
    have hi : n < 0 + (flatten ps).length := by rw [Nat.zero_add,← eq]; exact h
    obtain ⟨e,he,m,a,b⟩ := found g s n 0 ps (Nat.zero_le _) hi
    exact ⟨e,he,prop e m,a,b⟩

end JsProof.Objects.Intl.SegmentWalk
