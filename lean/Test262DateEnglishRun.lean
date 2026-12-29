import ObjectDateCanonical
import Test262DateDisplayRealm
import Test262Assert

/-! A sequence of independent Date allocations in the same heap. Each
comparison follows the constructor's parse and clipping and resolves
the inherited UTC method. The result is independent of timezone name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.DateEnglish
open Objects Objects.Dates DateDisplayRealm
open Values (Text)

structure Row where
  input : Text
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Row

def Row.ok (row : Row) :=
  (Canonical.parse row.input).any fun e =>
    (Display.render .universal none e).any fun s => decide (row.expected = s)

def check (p : Program) := p.all Row.ok

theorem independent (tz : Option Text) (e : Epoch) :
    Display.render .universal tz e = Display.render .universal none e := by
  cases e <;> rfl

inductive Runs : World Unit → Program → World Unit → Prop where
  | done : Runs w [] w
  | row : Canonical.Parsed a.input e → TimeClip.Clips (Canonical.number e) e →
      DateRealm.Created realm w e i t → Resolves t i .universal →
      (∀ tz, Display.Steps .universal tz t (.object i)
        (.normal (.primitive (.text s)),t.heap)) →
      Harness.same (.text a.expected) (.text s) = true →
      Runs t as last → Runs w (a :: as) last

theorem runs {w p} (pre : Ready w) (ok : check p = true) : ∃ t, Runs w p t := by
  induction p generalizing w with
  | nil => exact ⟨_,.done⟩
  | cons a as ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨valid,rest⟩ := ok
    unfold Row.ok at valid
    cases parsed : Canonical.parse a.input with
    | none => rw [parsed] at valid; cases valid
    | some e =>
      rw [parsed] at valid
      change (Display.render .universal none e).any (fun s => decide (a.expected = s)) = true at valid
      cases read : Display.render .universal none e with
      | none => rw [read] at valid; cases valid
      | some s =>
        rw [read] at valid
        have eq : a.expected = s := of_decide_eq_true valid
        have source := Canonical.parsed parsed
        obtain ⟨_,_,made⟩ := DateRealm.create pre.base source.valid
        have next := pre.keep made.extendsOld
        obtain ⟨_,tail⟩ := ih next rest
        exact ⟨_,.row source source.clipped made (next.resolves made.holds _)
          (fun tz => Display.sound (Display.present made.holds.slot ((independent tz e).trans read)))
          ((Harness.same_iff _ _).mpr (congrArg Values.Datum.text eq)) tail⟩

theorem join (k : Nat) {p : Program} (l : check (p.take k) = true)
    (r : check (p.drop k) = true) : check p = true := by
  induction k generalizing p with
  | zero => exact r
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a as =>
      change (a.ok && check (as.take n)) = true at l
      rw [Bool.and_eq_true] at l
      change (a.ok && check as) = true
      rw [Bool.and_eq_true];exact ⟨l.1,ih l.2 r⟩

def Verified (p : Program) := ∃ t, Runs initial p t

theorem verified {p} (ok : check p = true) : Verified p := runs ready ok

end JsProof.Test262.DateEnglish
