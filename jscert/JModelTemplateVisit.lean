import JModelTemplateRead
import Test262TemplateValuesCalls

/-!
A visit performs exactly one registry transaction. The assertions use
the resulting heap. Both the uncounted series and the reset/call/check
series thread the registry through distinct syntactic site numbers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateVisit
open Test262 Test262.TemplateValues
open GeneratorMeta (V num)
open TemplateRegistry (issue World)
open Objects (ObjectId Object)
open AsyncMachine (Ends)

def Checked (u : World) (i : ObjectId) (tag : Tag) :=
  ∀ q ∈ tag.tests, ∀ ops, Ends (TemplateRead.inspect ops i tag.literal q.field)
    u.heap q.expected u.heap

theorem visit {w t : World} {n : Nat} {i : ObjectId} {tag : Tag} (start : Ready w n) :
    (Ends (issue (site n) Template.base tag.literal.parts) w i t ∧ Checked t i tag) ↔
      Invoked w n tag i t := by
  rw [TemplateRegistry.issued start.1]
  constructor
  · rintro ⟨req,checked⟩
    have bound : tag.literal.parts.length ≤ Objects.Arrays.maxLength := by cases req <;> assumption
    have alive := req.live start.1
    exact ⟨req,(progress start req).2,alive,fun q m =>
      (TemplateRead.reads alive bound (fun _ _ _ h => (.typeError,h)) _ _).mp (checked q m _)⟩
  · intro done
    have bound : tag.literal.parts.length ≤ Objects.Arrays.maxLength := by
      cases done.issued <;> assumption
    exact ⟨done.issued,fun q m ops =>
      (TemplateRead.reads done.live bound ops _ _).mpr (done.compared q m)⟩

inductive Visits : World → Nat → List Tag → World → Prop where
  | empty : Visits w n [] w
  | cons {tag : Tag} : Ends (issue (site n) Template.base tag.literal.parts) w i t →
      Checked t i tag → Visits t (n+1) rest u → Visits w n (tag::rest) u

theorem visits {w t : World} {n : Nat} {tags : List Tag} (start : Ready w n) :
    Visits w n tags t ↔ CallsAll w n tags t := by
  constructor
  · intro runs
    induction runs with
    | empty => exact .done
    | cons issue checked _ tail =>
      have used := (visit start).mp ⟨issue,checked⟩
      exact .next used (tail (progress start used.issued).1)
  · intro runs
    induction runs with
    | done => exact .empty
    | next used _ tail =>
      obtain ⟨issued,checked⟩ := (visit start).mpr used
      exact .cons issued checked (tail (progress start used.issued).1)

def reset (c : Counter) : Flow.Linear.Code Object Unit := ImmutableMachine.put c.reset

def bump (c : Counter) : Flow.Linear.Code Object V := .action c.increment "counter not numeric"

def value (c : Counter) : Flow.Linear.Code Object V :=
  ImmutableMachine.ask fun h => VariableGlobal.value h (.name c.name)

inductive Counts (c : Counter) : Object → World → Nat → List Tag → Object → World → Prop where
  | empty : Counts c obj w n [] obj w
  | cons {tag : Tag} : Ends (reset c) obj () zero →
      Ends (issue (site n) Template.base tag.literal.parts) w i t →
      Ends (bump c) zero old after → Checked t i tag → Ends (value c) after (num 1) after →
      Counts c after t (n+1) rest last u → Counts c obj w n (tag::rest) last u

theorem counts {w t : World} {n : Nat} {c : Counter} {tags : List Tag} {obj last : Object} (start : Ready w n) :
    Counts c obj w n tags last t ↔ Counter.Sequence c obj w n tags last t := by
  constructor
  · intro runs
    induction runs with
    | empty => exact .done
    | cons init issue inc checked read _ tail =>
      have used := (visit start).mp ⟨issue,checked⟩
      exact .next (ImmutableMachine.update.mp init) used.issued
        (ImmutableMachine.action.mp inc) used (ImmutableMachine.query.mp read).1
        (tail (progress start used.issued).1)
  · intro runs
    induction runs with
    | done => exact .empty
    | next init _ inc used read _ tail =>
      obtain ⟨issued,checked⟩ := (visit start).mpr used
      exact .cons (ImmutableMachine.update.mpr init) issued
        (ImmutableMachine.action.mpr inc) checked (ImmutableMachine.query.mpr ⟨read,rfl⟩)
        (tail (progress start used.issued).1)

end JsProof.JSCert.Registered.TemplateVisit
