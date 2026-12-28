import Test262TemplateStepsCollect

/-!
A slash following either template terminator is division in this grammar.
The operand expressions are primitive literals with no reads or writes.
Their values do not depend on when a surrounding array is allocated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

namespace Division

def operand : Flow.Eval Datum Unit := fun d h => some (.normal (.primitive d),h)
def LiteralValue : Flow.Rules Datum Unit := fun d h o => o = (.normal (.primitive d),h)

theorem operand_iff (x h o) : operand x h = some o ↔ LiteralValue x h o :=
  ⟨fun eq => (Option.some.inj eq).symm, fun eq => congrArg some (Eq.symm eq)⟩

theorem simple : PrimitiveResults LiteralValue := by
  intro x h v t ok
  cases (show (.normal v,t) = (Objects.Completion.normal (.primitive x),h) from ok)
  exact ⟨_,rfl⟩

theorem transfers (ok : Flow.Steps numeric LiteralValue xs acc h (.normal text,t)) (w : Store) :
    t = h ∧ Flow.Steps numeric LiteralValue xs acc w (.normal text,w) := by
  induction xs generalizing h acc with
  | nil => cases ok; exact ⟨rfl,.endText⟩
  | cons hd xs ih =>
    cases ok with
    | @next d h m u s tv a tail _ head slot safe rest =>
      obtain ⟨x,read,converted⟩ := hole_transfer simple head
      have eq : (Objects.Completion.normal (Objects.Value.primitive x),u) =
          (Objects.Completion.normal (Objects.Value.primitive d),h) := read
      cases eq
      have first : Flow.Hole numeric LiteralValue d w (.normal m,w) :=
        .normal (a := Objects.Value.primitive d) (t := w) rfl
          (.value (Objects.Conversion.Exotic.run_iff.mp rfl) converted)
      obtain ⟨kept,more⟩ := ih rest
      exact ⟨kept,.next first slot safe more⟩

theorem independent (ok : Flow.Evaluates numeric LiteralValue l h (.normal text,t)) (w : Store) :
    t = h ∧ Flow.Evaluates numeric LiteralValue l w (.normal text,w) := by
  obtain ⟨valid,tv,slot,safe,steps⟩ := ok
  obtain ⟨kept,more⟩ := transfers steps w
  exact ⟨kept,valid,tv,slot,safe,more⟩

structure Term where
  left : Literal Datum
  divisor : Nat
  rest : List Nat
  deriving Repr, Lean.ToExpr

def term (q : Term) : Option V := do
  let (.normal text,_) ← Flow.evaluate numeric operand q.left ArrowBindings.initial | none
  let x ← NumericText.toNumber text
  let n ← ArrowTemplate.divide x (q.divisor::q.rest)
  pure (.primitive (.number n))

def Divided (q : Term) (v : V) :=
  ∃ s x n, (∀ h, Flow.Evaluates numeric LiteralValue q.left h (.normal s,h)) ∧
    NumericText.toNumber s = some x ∧ ArrowTemplate.Divides x (q.divisor::q.rest) n ∧
    v = .primitive (.number n)

theorem term_iff : term q = some v ↔ Divided q v := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,body,ok⟩ := unpack ok
    cases c with
    | normal text =>
      obtain ⟨x,parsed,ok⟩ := unpack ok
      obtain ⟨n,nums,ok⟩ := unpack ok
      cases ok
      exact ⟨_,_,_,fun h => (independent ((Flow.evaluate_iff operand_iff).mp body) h).2,
        parsed,ArrowTemplate.divide_iff.mp nums,rfl⟩
    | _ => cases ok
  · rintro ⟨s,x,n,all,parsed,steps,rfl⟩
    exact repack ((Flow.evaluate_iff operand_iff).mpr (all _))
      (repack parsed (repack (ArrowTemplate.divide_iff.mpr steps) rfl))

end Division

end JsProof.Test262.TemplateSteps
