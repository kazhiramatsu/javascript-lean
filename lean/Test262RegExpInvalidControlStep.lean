import Test262RegExpInvalidControlFilter

/-! A command first computes the subject, invokes exec, and only
then checks the returned value. A short-circuited guard applies to
the comparison, never to the exec call preceding the guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalidControl
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpContext (Literal Invoked)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)

inductive Subject where
  | source
  | part (start : Nat)
  | text (s : Text)
  | wrapped
  | letter
  deriving Repr, Lean.ToExpr

structure Local where
  source : Text
  letter : Text
  wrapped : Text

def Subject.read (x : Local) : Subject → Text
  | .source => x.source
  | .part n => Strings.Segment.substring.answer x.source (.natural n) none
  | .text s => s
  | .wrapped => x.wrapped
  | .letter => x.letter

set_option exponentiation.threshold 4096
theorem substring (x : Local) (safe : n ≤ 2^53) :
    Subject.read x (.part n) = Strings.Segment.substring.answer x.source
      (ArraySearch.truncate (.ofNat n)) none := by
  rw [ArraySearch.trunc_nat safe];rfl

inductive Guard where
  | sameNull
  | different
  | unlessEqual
  deriving Repr, Lean.ToExpr

def Guard.check (x : Local) (hit : Bool) : Guard → Bool
  | .sameNull => !hit
  | .different => hit
  | .unlessEqual => Harness.strict (.text x.wrapped) (.text x.letter) || !hit

def Guard.Passed (x : Local) (a : AnswerId) : Guard → Prop
  | .sameNull => RegExpUnit.external a = .primitive .null
  | .different => RegExpUnit.external a ≠ .primitive .null
  | .unlessEqual => Harness.strict (.text x.wrapped) (.text x.letter) = true ∨
    RegExpUnit.external a = .primitive .null

theorem guarded {g : Guard} {a : AnswerId} (ok : g.check x a.isSome = true) :
    g.Passed x a := by
  cases g with
  | sameNull => cases a with
    | none => rfl
    | some => cases ok
  | different => cases a with
    | none => cases ok
    | some => intro eq;cases eq
  | unlessEqual => cases a with
    | none => exact Or.inr rfl
    | some => exact Or.inl (by simpa only [Guard.check, Option.isSome_some, Bool.not_true,
        Bool.or_false] using ok)

structure Probe where
  subject : Subject
  expect : Guard
  deriving Repr, Lean.ToExpr

def probe (p : Rule) (x : Local) : List Probe → Bool
  | [] => true
  | q :: rest =>
    match invoke p (q.subject.read x) with
    | some b => q.expect.check x b && probe p x rest
    | none => false

inductive Calls (p : Rule) (i : ObjectId) (x : Local) : List Probe → World → World → Prop where
  | done : Calls p i x [] h h
  | next : Ran p i (q.subject.read x) h a t → q.expect.Passed x a →
      Calls p i x rest t u → Calls p i x (q :: rest) h u

theorem calls (old : Frame h) (fresh : h.node i = some StringFlags.literal)
    (ok : probe p x qs = true) : ∃ t, Calls p i x qs h t ∧ Frame t := by
  induction qs generalizing h with
  | nil => exact ⟨h,.done,old⟩
  | cons q rest ih =>
    rw [probe] at ok
    split at ok
    next b called =>
      obtain ⟨this,thenDo⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,t,step,seen⟩ := ran old fresh called
      obtain ⟨u,tail,last⟩ := ih step.frame step.fresh thenDo
      rw [← seen] at this
      exact ⟨u,.next step (guarded this) tail,last⟩
    next => cases ok

end JsProof.Test262.RegExpInvalidControl
