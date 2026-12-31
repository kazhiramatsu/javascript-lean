import Test262SmClassNamesSequence

/-!
Thread a single error heap through both reference checks, the three Function batches and the JSON parse check. The final allocation count is exact and independent of rendering policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open TryCatch (World)

-- The object member production after an opening brace requires
-- a closing brace or a quoted JSONString. '[' cannot begin either.
def rejectsJSON : Text → Bool
  | 123::91::_ => true
  | _ => false

theorem json_iff {s} : rejectsJSON s = true ↔ ∃ t, s = 123 :: 91 :: t := by
  constructor
  · intro ok
    unfold rejectsJSON at ok
    split at ok
    · exact ⟨_,rfl⟩
    · cases ok
  · rintro ⟨_,rfl⟩
    rfl

def start := HarnessSelf.initial
def afterFirst := next .reference start
def afterSecond := next .reference afterFirst

structure Failures (p : Program) (t : World) : Prop where
  first : Checked .reference start afterFirst
  second : Checked .reference afterFirst afterSecond
  shapes : ∃ a b c,
    Dynamic.Errors p.head.first afterSecond a ∧
    (∃ u, p.head.json = 123 :: 91 :: u) ∧
    Checked .syntax a b ∧ Dynamic.Errors p.middle.decimal b c ∧
    Dynamic.Errors p.tail c t

def failureChecks (p : Program) :=
  p.head.first.all Dynamic.rejected && rejectsJSON p.head.json &&
  p.middle.decimal.all Dynamic.rejected && p.tail.all Dynamic.rejected

theorem failure_iff {p : Program} : failureChecks p = true ↔ ∃ t, Failures p t := by
  have init := SmIntrinsicError.initial
  have first := init.after .reference
  have second := first.after .reference
  constructor
  · intro ok
    obtain ⟨earlier,z⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨early,y⟩ := Bool.and_eq_true_iff.mp earlier
    obtain ⟨x,j⟩ := Bool.and_eq_true_iff.mp early
    obtain ⟨a,a1,a2⟩ := (Dynamic.errors_iff second).mp x
    obtain ⟨b,b1,b2⟩ := (Dynamic.errors_iff (a2.after .syntax)).mp y
    obtain ⟨t,c1,_⟩ := (Dynamic.errors_iff b2).mp z
    exact ⟨t,init.checked _,first.checked _,
      ⟨_,_,_,a1,json_iff.mp j,a2.checked _,b1,c1⟩⟩
  · rintro ⟨_,_,_,a,b,c,firstBatch,j,_,secondBatch,lastBatch⟩
    have recover : ∀ {ss h t}, Dynamic.Errors ss h t → ss.all Dynamic.rejected = true := by
      intro ss h t trace
      induction trace with
      | done => rfl
      | more bad _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨Dynamic.rejected_iff.mpr bad,ih⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨recover firstBatch,json_iff.mpr j⟩,recover secondBatch⟩,recover lastBatch⟩

def Program.plain (p : Program) := p.head.early ++ [p.head.shape,p.middle.keyPair]

def Program.expected (p : Program) :=
  decide (p.head.first.length = 14 ∧ p.middle.decimal.length = 8 ∧ p.tail.length = 28 ∧
    p.middle.own = [0,2,2,2] ∧ p.middle.indices = [0,1,2] ∧ p.middle.far = 2999 ∧
    p.textKey = [3,2] ∧ p.symbolKey = [5,4] ∧ p.log = ascii "abcde" ∧ p.last = [1,2,3])

def Program.growth (p : Program) :=
  decide (0 < p.middle.generated.size ∧ p.middle.generated.size ≤ Arrays.maxLength ∧
    p.middle.generated.expected = ascii "ok" ∧ p.middle.generated.finalExpected = ascii "ok")

theorem Failures.count {p t} (run : Failures p t) (counts : p.expected = true) :
    t.nodes.length = start.nodes.length + 53 := by
  obtain ⟨x,y,z,_⟩ := of_decide_eq_true counts
  obtain ⟨_,_,_,a,_,b,c,d⟩ := run.shapes
  rw [d.effects.1,c.effects.1,b.effects.1,a.effects.1,run.second.effects.1,run.first.effects.1,x,y,z]

def approved (p : Program) := failureChecks p && SmMethodLiteral.checkAll p.plain &&
  Pause.executed p.row && p.expected && p.growth

end JsProof.Test262.SmClassNames
