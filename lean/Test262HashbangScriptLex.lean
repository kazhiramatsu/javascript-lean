import Test262WhiteLex
import TestNegativeRawGrammar

/-!
The Script-only first token is read from actual source bytes starting at offset zero. No byte order mark, invisible front or metadata stripping is allowed. The residual grammar has no second hashbang.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangScript
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Negative.Header (separator)
open JsProof.Objects.Assign (bind_some_iff)

/-- Consume exactly the comment characters. The first real terminator
remains available to the ordinary scanner. -/
def tail : Input → Input
  | [] => []
  | c::cs => if separator c cs then c::cs else tail cs

inductive Skipped : Input → Input → Prop
  | eof : Skipped [] []
  | endLine : separator c cs = true → Skipped (c::cs) (c::cs)
  | more : separator c cs = false → Skipped cs rest → Skipped (c::cs) rest

theorem tail_iff : tail cs = rest ↔ Skipped cs rest := by
  constructor
  · intro h
    subst rest
    induction cs with
    | nil => exact .eof
    | cons c cs ih =>
      rw [tail]
      cases ok : separator c cs with
      | false => exact .more ok ih
      | true => exact .endLine ok
  · intro proof
    induction proof with
    | eof => rfl
    | endLine yes => rw [tail,yes];rfl
    | more no _ ih => rw [tail,no];exact ih

theorem Skipped.boundary (h : Skipped cs rest) :
    (rest = [] ∨ ∃ c ds, rest = c::ds ∧ separator c ds = true) ∧
    ∃ front, cs = front ++ rest := by
  induction h with
  | eof => exact ⟨.inl rfl,[],rfl⟩
  | endLine yes => exact ⟨.inr ⟨_,_,rfl,yes⟩,[],rfl⟩
  | @more c cs rest _ _ ih =>
    obtain ⟨v,front,eq⟩ := ih
    exact ⟨v,c::front,by rw [eq];rfl⟩

theorem Skipped.unique (a : Skipped cs x) (b : Skipped cs y) : x = y :=
  (tail_iff.mpr a).symm.trans (tail_iff.mpr b)

def split : Input → Option Input
  | '#'::'!'::cs => some (tail cs)
  | _ => none

theorem split_iff :
    split cs = some rest ↔ ∃ after, cs = '#'::'!'::after ∧ Skipped after rest := by
  constructor
  · intro h
    unfold split at h
    split at h
    next cs => exact ⟨cs,rfl,tail_iff.mp (Option.some.inj h)⟩
    next => cases h
  · rintro ⟨after,rfl,h⟩
    exact congrArg some (tail_iff.mpr h)

theorem no_prefix (c : Char) (cs : Input) (ne : c ≠ '#') : split (c::cs) = none := by
  cases ok : split (c::cs) with
  | none => rfl
  | some rest =>
    obtain ⟨_,eq,_⟩ := split_iff.mp ok
    exact (ne (List.cons.inj eq).1).elim

theorem bom (cs : Input) :
    split (bytes "\uFEFF" ++ cs) = none ∧ split ('\uFEFF'::cs) = none := ⟨rfl,rfl⟩

def scan (cs : Input) : Option Tokens := (split cs).bind WhiteLex.tokenize

def Scanned (cs : Input) (ts : Tokens) :=
  ∃ raw rest, cs = '#'::'!'::raw ∧ Skipped raw rest ∧ WhiteLex.Scanned false rest ts

theorem scanned (ok : scan cs = some ts) : Scanned cs ts := by
  obtain ⟨rest,eq,good⟩ := bind_some_iff.mp ok
  obtain ⟨after,marker,yes⟩ := split_iff.mp eq
  exact ⟨after,rest,marker,yes,WhiteLex.sound good⟩

theorem zero (ok : Scanned cs ts) :
    (Negative.RawErrors.Hashbang.mk 0 .literal .literal).Valid ∧
    ∃ after rest, cs = '#'::'!'::after ∧ rest = tail after ∧
      WhiteLex.Scanned false rest ts := by
  obtain ⟨after,rest,marker,yes,scan⟩ := ok
  exact ⟨⟨rfl,rfl,rfl⟩,after,rest,marker,(tail_iff.mpr yes).symm,scan⟩

end JsProof.Test262.HashbangScript
