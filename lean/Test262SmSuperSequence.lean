import Test262SmSuperSequenceCompound

/-!
Each dynamic assertion is equivalent to a lookup on the relevant intermediate store. The fixed TypeError and absent prop2 assertions are part of Element and SavedKey.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSequence
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDispatch (Changed update_iff number)

def approved (p : Program) :=
  HarnessSelf.equal (num 1) (num p.expectedFirst) &&
    (HarnessSelf.equal (num 2) (num p.expectedSecond) &&
    (HarnessSelf.equal (num p.result) (num p.expectedProp) &&
    (HarnessSelf.equal (num 0) (num p.expectedZero) &&
    (HarnessSelf.equal (flag true) (flag p.observed) &&
      HarnessSelf.equal (join p) (text p.summary)))))

def Assertions (p : Program) :=
  got plusOne "methodCalled" (num p.expectedFirst) ∧
  got plusTwo "methodCalled" (num p.expectedSecond) ∧
  got (stored p.result) "prop" (num p.expectedProp) ∧
  got (fourth p.result) "prop1" (num p.expectedZero) ∧
  localValue 28 (final p) = some (.normal (flag p.observed),final p) ∧
  got (final p) "horse" (text p.summary)

structure Runs (p : Program) : Prop where
  setup : Setup
  key : Element p.result
  one : FirstCall p.result
  two : SecondCall
  base : AssignmentStep p.result
  saved : SavedKey p.result
  plain : Plain p
  combined : Combined p
  checks : Assertions p

theorem got_iff {h k actual} (e : got h k actual) (expected : V) :
    HarnessSelf.equal actual expected = true ↔ got h k expected := by
  rw [HarnessSelf.same_iff]
  constructor
  · intro eq
    cases eq
    exact e
  · intro other
    have same := Get.deterministic e other
    cases same
    rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  have marker : HarnessSelf.equal (flag true) (flag p.observed) = true ↔
      localValue 28 (final p) = some (.normal (flag p.observed),final p) := by
    rw [HarnessSelf.same_iff,(combined p).flagSet]
    cases p.observed <;> exact ⟨fun eq => by cases eq <;> rfl,fun eq => by cases eq <;> rfl⟩
  have matched : approved p = true ↔ Assertions p := by
    unfold approved Assertions
    rw [Bool.and_eq_true,got_iff (firstRun p.result).counter,
      Bool.and_eq_true,got_iff secondRun.counter,
      Bool.and_eq_true,got_iff (assignmentStep p.result).got,
      Bool.and_eq_true,got_iff (savedKey p.result).stored,
      Bool.and_eq_true,marker,got_iff (combined p).receiver]
  exact ⟨fun ok => ⟨setup,element _,firstRun _,secondRun,assignmentStep _,savedKey _,plain _,combined _,
    matched.mp ok⟩,fun run => matched.mpr run.checks⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperSequence
