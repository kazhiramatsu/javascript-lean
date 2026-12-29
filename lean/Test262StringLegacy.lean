import Test262StringLegacyRead

/-!
The only admitted Script statements are complete assertions. A leaf is an assertion, an empty line or a whole-line comment. Every binary join inserts exactly one LF. The header check and source echo preserve all physical boundaries. The strict variant is never enabled for this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLegacy
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)

/-- The input uses UTF-8 bytes. Reject all four LineTerminator scalars
without discarding other text beginning with byte E2, such as U+2209. -/
def safe : Input → Bool
  | [] => true
  | c::tail =>
    c != '\r' && c != '\n' &&
      !(c == '\xe2' && match tail with
        | '\x80'::d::_ => d == '\xa8' || d == '\xa9'
        | _ => false) && safe tail

def gap : Input → Bool
  | [] | '/'::'/'::_ => true
  | _ => false

def line (s : String) : Option (List Question) := do
  let cs := bytes s
  guard (safe cs)
  if gap cs then pure [] else pure [← checked false cs]

inductive Row (s : String) : List Question → Prop
  | trivia (whole : safe (bytes s) = true) (blank : gap (bytes s) = true) : Row s []
  | probe (whole : safe (bytes s) = true) (active : gap (bytes s) ≠ true)
      (ok : Assertion false (bytes s) q) : Row s [q]

theorem row_iff : line s = some qs ↔ Row s qs := by
  constructor
  · intro ok
    obtain ⟨_,whole,ok⟩ := unpack ok
    split at ok
    next trivial => cases ok; exact .trivia (allowed whole) trivial
    next active =>
      obtain ⟨q,seen,ok⟩ := unpack ok
      cases ok
      exact .probe (allowed whole) active (checked_iff.mp seen)
  · intro ok
    cases ok with
    | trivia whole blank =>
      refine repack (permit whole) ?_
      rw [ite_eq_left blank];rfl
    | probe whole active ran =>
      refine repack (permit whole) ?_
      rw [ite_eq_right active]
      exact repack (checked_iff.mpr ran) rfl

def join (a b : String) := a ++ "\n" ++ b

inductive Sequence : String → List Question → Prop
  | atom : Row s qs → Sequence s qs
  | pair : Sequence l xs → Sequence r ys → Sequence (join l r) (xs ++ ys)

theorem Sequence.every (ok : Sequence s qs) (mem : q ∈ qs) :
    ∃ raw, Assertion false (bytes raw) q ∧ safe (bytes raw) = true := by
  induction ok with
  | atom row =>
    cases row with
    | trivia => cases mem
    | probe whole _ hit =>
      cases mem with
      | head => exact ⟨_,hit,whole⟩
      | tail _ bad => cases bad
  | pair _ _ left right =>
    cases List.mem_append.mp mem with
    | inl a => exact left a
    | inr b => exact right b

def valid (s : String) : Bool := (line s).isSome

def questions (s : String) : List Question := (line s).getD []

theorem certified (ok : valid s = true) : Row s (questions s) := by
  apply row_iff.mp
  cases read : line s with
  | none => rw [valid,read] at ok;cases ok
  | some qs => rw [questions,read];rfl

structure Source where
  body : String
  items : List Question
  proof : Sequence body items

def leaf (s : String) (ok : valid s = true) : Source :=
  ⟨s,questions s,.atom (certified ok)⟩

def concat (l r : Source) : Source :=
  ⟨join l.body r.body,l.items ++ r.items,.pair l.proof r.proof⟩

def candidate (rows : List String) : Bool :=
  rows.all valid && rows.any (fun s => !(questions s).isEmpty)

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ header body qs, src = script strict (header ++ body) ∧
    headerOK header = true ∧ Sequence body qs ∧ qs.isEmpty = false

theorem pass_sloppy (tree : Source) {raw header : String} (bind : raw = header ++ tree.body)
    (comment : headerOK header = true) (active : tree.items.isEmpty = false) :
    Pass false (script false raw) :=
  ⟨rfl,header,tree.body,tree.items,bind,comment,tree.proof,active⟩

theorem no_strict (src : String) : ¬ Pass true src := by
  rintro ⟨bad,_⟩;cases bad

theorem established (ok : Pass strict src) :
    ∃ s q, Assertion false (bytes s) q ∧ ∃ u tail, q.rhs = u::tail ∧ u < 256 := by
  obtain ⟨_,_,_,qs,_,_,seq,active⟩ := ok
  cases qs with
  | nil => cases active
  | cons q qs =>
    obtain ⟨s,ran,_⟩ := seq.every (.head _)
    exact ⟨s,q,ran,ran.nonsilent⟩

end JsProof.Test262.StringLegacy
