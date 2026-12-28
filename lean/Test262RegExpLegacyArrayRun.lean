import Test262RegExpArrayMessage
import Test262RegExpLegacyPattern

/-! Execute the actual pattern before creating the expected array.
The loop observes index, input and length on distinct array objects.
Its message expression is evaluated for every compared element. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyArray
open Objects
open Values (Text)
open RegExpArrayMessage (Message Reported report)

structure Program where
  source : RegExpContext.Literal
  input : Text
  expected : RegExpArray.Expected
  message : Message
  deriving Lean.ToExpr

def Program.entry (p : Program) : RegExpContext.Program :=
  ⟨p.source,⟨.exec,.text p.input,.array p.expected⟩⟩

def check (p : Program) :=
  let (i,t) := RegExpContext.start p.entry
  match RegExpContext.evaluate p.entry i t.heap with
  | none => false
  | some u => RegExpArrayMessage.all u p.message p.expected.entries.length

theorem existing {S : Type} {ops : RegExpUnit.Ops S} {h t : Heap S}
    (hit : RegExpCore.Committed ops code text i r h (.normal (some j),t)) :
    ∃ o, t.node j = some o := by
  unfold RegExpCore.Committed at hit
  split at hit
  · cases hit with
    | normal _ after =>
      split at after
      · cases after with
        | found _ _ present => exact ⟨_,present⟩
      · cases after
  · cases hit with
    | found _ _ present => exact ⟨_,present⟩

theorem distinct
    (ran : RegExpContext.Invoked rule i .exec v t (.normal a,h))
    (value : RegExpContext.project .exec a = Objects.Value.object j)
    (made : RegExpArray.Made h xs k u) : j ≠ k := by
  intro same
  subst k
  cases a with
  | none => cases value
  | some idx =>
    change Objects.Value.object idx = Objects.Value.object j at value
    cases value
    obtain ⟨_,_,_,_,run⟩ := ran.entered
    cases run.2 with
    | normal _ after =>
      cases after with
      | normal _ hit =>
        obtain ⟨_,_,committed⟩ := hit
        obtain ⟨_,present⟩ := existing committed
        obtain ⟨_,_,_,_,_,absent,_⟩ := made
        rw [absent] at present
        cases present

def Verified (p : Program) :=
  let (i,t) := RegExpContext.start p.entry
  RegExpContext.Verified p.entry ∧
  ∃ a h actual expected u,
    RegExpContext.Invoked p.source.rule i .exec (.text p.input) t.heap (.normal a,h) ∧
    RegExpContext.project .exec a = Objects.Value.object actual ∧
    RegExpArray.Made h p.expected expected u ∧ actual ≠ expected ∧
    RegExpArray.Observed u ⟨actual,expected⟩ p.expected.entries.length p.expected.brand ∧
    Reported u ⟨actual,expected⟩ p.expected.entries.length p.message 0

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  dsimp only at ok
  split at ok
  next => cases ok
  next u hit =>
    have base : RegExpContext.check p.entry = true := by rw [RegExpContext.check,hit];rfl
    refine ⟨RegExpContext.verified base,?_⟩
    obtain ⟨a,h,ran,seen⟩ := RegExpContext.checked hit
    change RegExpLiteral.Observed h (RegExpContext.project .exec a) (.array p.expected) u at seen
    generalize eq : RegExpContext.project .exec a = v at seen
    cases seen with
    | array got =>
      obtain ⟨k,made,observed⟩ := got
      refine ⟨a,h,_,k,u,ran,eq,made,distinct ran eq made,observed,(report observed.elements ok).2⟩

end JsProof.Test262.RegExpLegacyArray
