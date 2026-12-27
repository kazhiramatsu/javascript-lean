import Test262NumericText

/-! ECMA-262 (2025) §§12.2, 12.3 and 22.1.3.32.1. All members of
WhiteSpace and LineTerminator are BMP code points. Scanning the two
ends by code unit therefore never splits a pair. The same predicate
also defines whitespace for the StringNumericLiteral reader. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Trimming
open Values (Text)
open Test262.NumericText (space)

inductive Side where
  | start | finish | both
  deriving Repr, Lean.ToExpr, DecidableEq

def strip : Side → Text → Text
  | .start,s => s.dropWhile space
  | .finish,s => (s.reverse.dropWhile space).reverse
  | .both,s => Test262.NumericText.trim s

inductive Leading : Text → Text → Prop where
  | empty : Leading [] []
  | stop : space u = false → Leading (u :: xs) (u :: xs)
  | skip : space u = true → Leading xs ys → Leading (u :: xs) ys

def Trims : Side → Text → Text → Prop
  | .start,s,t => Leading s t
  | .finish,s,t => Leading s.reverse t.reverse
  | .both,s,t => ∃ mid, Leading s mid ∧ Leading mid.reverse t.reverse

variable {s t : Text}

theorem leading (s : Text) : Leading s (s.dropWhile space) := by
  induction s with
  | nil => exact .empty
  | cons u xs ih =>
    cases h : space u with
    | false => rw [List.dropWhile_cons,h];exact .stop h
    | true => rw [List.dropWhile_cons,h];exact .skip h ih

theorem Leading.eq (proof : Leading s t) : s.dropWhile space = t := by
  induction proof with
  | empty => rfl
  | stop h => rw [List.dropWhile_cons,h];rfl
  | skip h _ ih => rw [List.dropWhile_cons,h];exact ih

theorem Leading.decompose (proof : Leading s t) :
    ∃ pre, s = pre ++ t ∧ (∀ u ∈ pre, space u = true) ∧
      (∀ u rest, t = u :: rest → space u = false) := by
  induction proof with
  | empty => exact ⟨[],rfl,(fun _ h => nomatch h),fun _ _ h => nomatch h⟩
  | stop no => exact ⟨[],rfl,(fun _ h => nomatch h),fun _ _ h => by cases h;exact no⟩
  | @skip u xs ys h _ ih =>
    obtain ⟨pre,eq,all,stopped⟩ := ih
    refine ⟨u :: pre,congrArg (List.cons u) eq,?_,stopped⟩
    intro v member
    cases member with
    | head => exact h
    | tail _ rest => exact all _ rest

theorem strip_iff {side : Side} : strip side s = t ↔ Trims side s t := by
  cases side with
  | start =>
    exact ⟨fun h => h ▸ leading s,fun ok => Leading.eq ok⟩
  | finish =>
    constructor
    · rintro rfl
      rw [Trims,strip,List.reverse_reverse]
      exact leading _
    · intro ok
      rw [strip,Leading.eq ok,List.reverse_reverse]
  | both =>
    constructor
    · rintro rfl
      rw [Trims,strip,Test262.NumericText.trim,List.reverse_reverse]
      exact ⟨_,leading _,leading _⟩
    · rintro ⟨mid,front,back⟩
      rw [strip,Test262.NumericText.trim,front.eq,back.eq,List.reverse_reverse]

theorem Leading.size (proof : Leading s t) : t.length ≤ s.length := by
  obtain ⟨pre,rfl,_⟩ := proof.decompose
  rw [List.length_append]
  exact Nat.le_add_left _ _

theorem Leading.valid (proof : Leading s t) (valid : Text.Valid s) : Text.Valid t := by
  obtain ⟨_,rfl,_⟩ := proof.decompose
  exact (Text.valid_append.mp valid).2

theorem reverse_valid (valid : Text.Valid s) : Text.Valid s.reverse :=
  fun u hit => valid u (List.mem_reverse.mp hit)

theorem Leading.representable (proof : Leading s t) (rep : Text.Representable s) :
    Text.Representable t := ⟨proof.valid rep.1,Nat.le_trans proof.size rep.2⟩

theorem trailing (proof : Leading s.reverse t.reverse) (rep : Text.Representable s) :
    Text.Representable t := by
  have vt := reverse_valid (proof.valid (reverse_valid rep.1))
  rw [List.reverse_reverse] at vt
  have size := proof.size
  rw [List.length_reverse,List.length_reverse] at size
  exact ⟨vt,Nat.le_trans size rep.2⟩

theorem representable (side : Side) (rep : Text.Representable s) :
    Text.Representable (strip side s) := by
  have h : Trims side s (strip side s) := strip_iff.mp rfl
  cases side with
  | start => exact Leading.representable h rep
  | finish => exact trailing h rep
  | both =>
    obtain ⟨_,front,back⟩ := h
    exact trailing back (front.representable rep)

end JsProof.Objects.Strings.Trimming
