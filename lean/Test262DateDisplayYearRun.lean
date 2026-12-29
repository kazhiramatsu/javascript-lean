import Test262DateDisplayYearPolicy
import Test262Assert

/-! All declarations run first, in source order. Their string values
are kept for a second pass that allocates and reads the split arrays. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateDisplayYear
open Objects Objects.Dates DateDisplayRealm
open Values (Text)

inductive Declarations (names : Names) :
    World Unit → Program → List Text → World Unit → Prop where
  | done : Declarations names w [] [] w
  | more : Canonical.Parsed r.input (.finite n) →
      TimeClip.Clips (Canonical.number (.finite n)) (.finite n) →
      DateRealm.Created realm w (.finite n) i t →
      Resolves t i r.method → Display.Steps r.method (names n) t (.object i)
        (.normal (.primitive (.text s)),t.heap) →
      Declarations names t rows xs last → Declarations names w (r::rows) (s::xs) last

inductive Assertions : Heap Unit → Program → List Text → Heap Unit → Prop where
  | done : Assertions h [] [] h
  | more : Extracted h s y t → Harness.same (.text y) (.text r.expected) = true →
      Assertions t rows xs last → Assertions h (r::rows) (s::xs) last

theorem prepare {zone names w p} (host : Policy zone names) (pre : Ready w)
    (ok : checkAs zone p = true) : ∃ t xs, Declarations names w p xs t ∧
      ∀ h, ∃ u, Assertions h p xs u := by
  induction p generalizing w with
  | nil => exact ⟨_,_,.done,fun _ => ⟨_,.done⟩⟩
  | cons r rows ih =>
    rw [checkAs,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨n,f,run⟩ := computed host ok.1
    obtain ⟨_,_,made⟩ := DateRealm.create pre.base run.source.valid
    have next := pre.keep made.extendsOld
    obtain ⟨_,_,more,continueChecks⟩ := ih next ok.2
    refine ⟨_,_,.more run.source run.source.clipped made (next.resolves made.holds _)
      (Display.sound (Display.present made.holds.slot run.display)) more,?_⟩
    intro h
    obtain ⟨t,read⟩ := extract (run.selected (names n)) h
    obtain ⟨_,tail⟩ := continueChecks t
    exact ⟨_,.more read ((Harness.same_iff _ _).mpr (congrArg Values.Datum.text run.expected)) tail⟩

def Completed (names : Names) (p : Program) : Prop :=
  ∃ t xs u, Declarations names initial p xs t ∧ Assertions t.heap p xs u

theorem complete {zone p names} (host : Policy zone names) (ok : checkAs zone p = true) :
    Completed names p := by
  obtain ⟨t,_,declared,remaining⟩ := prepare host ready ok
  obtain ⟨_,compared⟩ := remaining t.heap
  exact ⟨t,_,_,declared,compared⟩

theorem join {zone} (k : Nat) {p : Program} (l : checkAs zone (p.take k) = true)
    (r : checkAs zone (p.drop k) = true) : checkAs zone p = true := by
  induction k generalizing p with
  | zero => exact r
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a rest =>
      change (Row.ok zone a && checkAs zone (rest.take n)) = true at l
      rw [Bool.and_eq_true] at l
      change (Row.ok zone a && checkAs zone rest) = true
      rw [Bool.and_eq_true]
      exact ⟨l.1,ih l.2 r⟩

abbrev check := checkAs false

def Verified (p : Program) : Prop := ∀ names, Completed names p

theorem verified {p} (ok : check p = true) : Verified p :=
  fun names => complete (.independent names) ok

end JsProof.Test262.DateDisplayYear
