import ObjectRegExpBufferSyntax
import ObjectRegExpDirectional

/-! A capture-free expression language for the buffer boundary
proposal. End-of-input with the multiline flag stays distinct from
the absolute and optional-final-terminator assertions. Every buffer
check uses the position viewed in the original direction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.RegExpBuffer
open Values (Text Number)
open RegExpCore (Cursor Matcher Forward Before)
open RegExpDirections (Dir align Aligned)

def atBuffer (s : Text) (d : Dir) (a : Anchor) : Matcher := fun x k =>
  let y := align s d .forward x
  if a.accept y.index y.rest then k x else none

theorem boundary_iff :
    atBuffer s d a x k = some y ↔
      Accepted a (align s d .forward x).index (align s d .forward x).rest ∧ k x = some y := by
  rw [atBuffer,← accept_iff]
  dsimp only
  split
  next ok => exact ⟨fun hit => ⟨ok,hit⟩,And.right⟩
  next no => exact ⟨(fun hit => nomatch hit),fun hit => False.elim (no hit.1)⟩

theorem original {s d x} (state : Aligned s d x) (ok : atBuffer s d a x k = some y) :
    let i := (align s d .forward x).index
    i ≤ s.length ∧ Accepted a i (s.drop i) ∧ k x = some y := by
  obtain ⟨yes,done⟩ := boundary_iff.mp ok
  obtain ⟨small,tail⟩ := RegExpDirections.aligned state .forward
  rw [tail] at yes
  exact ⟨small,yes,done⟩

theorem absolute (s : Text) (a : Anchor) (x : Cursor) (k : RegExpCore.Continue) :
    atBuffer s .forward a x k = a.matcher x k := rfl

theorem buffer_forward (s d a) : Forward (atBuffer s d a) := by
  constructor
  · intro x k y hit
    exact ⟨x,.refl x,(boundary_iff.mp hit).2⟩
  · intro x k t same
    unfold atBuffer
    rw [same _ (Before.refl x)]

inductive Piece where
  | empty
  | one (c : Nat)
  | any
  | line
  | finish
  | buffer (a : Anchor)
  | seq (left right : Piece)
  | alt (left right : Piece)
  | look (way : Dir) (positive : Bool) (body : Piece)
  deriving Repr, DecidableEq, Lean.ToExpr

def compile (s : Text) (multi : Bool) : Dir → Piece → Matcher
  | _,.empty => RegExpCore.epsilon
  | _,.one c => RegExpCore.character (fun x => decide (x = c))
  | _,.any => RegExpCore.character (fun _ => true)
  | _,.line => RegExpCore.character terminator
  | d,.finish => RegExpDirections.anchor s d multi (.line true)
  | d,.buffer a => atBuffer s d a
  | d,.seq p q => RegExpDirections.concatenate d (compile s multi d p) (compile s multi d q)
  | d,.alt p q => RegExpCore.either (compile s multi d p) (compile s multi d q)
  | d,.look way positive p =>
    RegExpContext.peek positive (fun x k => compile s multi way p (align s d way x) k)

theorem advancing (s : Text) (m : Bool) (d : Dir) (p : Piece) : Forward (compile s m d p) := by
  induction p generalizing d with
  | empty => exact RegExpCore.empty_forward
  | one | any | line => exact RegExpCore.character_forward _
  | finish => exact RegExpDirections.anchored _ _ _ _
  | buffer => exact buffer_forward _ _ _
  | seq p q h g =>
    cases d with
    | forward => exact (h _).sequence (g _)
    | backward => exact (g _).sequence (h _)
  | alt _ _ h g => exact (h d).either (g d)
  | look => exact RegExpContext.peek_forward _ _

end JsProof.Objects.RegExpBuffer
