import Test262TemplateStepsSlot

/-!
For any evaluator returning primitive values, normal untagged evaluation
and successful tagged substitution evaluation from the same initial state
have identical effects. This excludes objects with effectful ToPrimitive.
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

/-- Tagged substitution evaluation, on its normal domain, carries
values without applying ToString. The marker pieces are still needed
to construct the template object before starting this traversal. -/
def collect (run : Flow.Eval A S) :
    List (A × Segment) → Heap S → Option (List V × Heap S)
  | [],h => some ([],h)
  | (x,_)::xs,h => do
    let (.normal v,t) ← run x h | none
    let (vs,u) ← collect run xs t
    pure (v::vs,u)

inductive Collected (E : Flow.Rules A S) :
    List (A × Segment) → Heap S → List V → Heap S → Prop where
  | nil : Collected E [] h [] h
  | cons : E x h (.normal v,t) → Collected E xs t vs u → Collected E ((x,s)::xs) h (v::vs) u

variable {S A : Type} {run : Flow.Eval A S} {E : Flow.Rules A S}

theorem collect_iff (exec : ∀ x h o, run x h = some o ↔ E x h o) :
    collect run xs h = some (vs,t) ↔ Collected E xs h vs t := by
  constructor
  · intro ok
    induction xs generalizing h vs with
    | nil => cases ok; exact .nil
    | cons item xs ih =>
      obtain ⟨x,s⟩ := item
      obtain ⟨⟨c,u⟩,first,rest⟩ := unpack ok
      cases c with
      | normal v =>
        obtain ⟨⟨_,_⟩,tail,rest⟩ := unpack rest
        cases rest
        exact .cons ((exec _ _ _).mp first) (ih tail)
      | _ => cases rest
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack ((exec _ _ _).mpr first) (repack ih rfl)

theorem Collected.size (steps : Collected E xs h vs t) : vs.length = xs.length := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Collected.deterministic (exec : ∀ x h o, run x h = some o ↔ E x h o)
    (left : Collected E xs h vs t) (right : Collected E xs h ws u) :
    (vs,t) = (ws,u) :=
  Option.some.inj (((collect_iff exec).mpr left).symm.trans ((collect_iff exec).mpr right))

def PrimitiveResults (E : Flow.Rules A S) :=
  ∀ x h v t, E x h (.normal v,t) → ∃ d, v = .primitive d

theorem hole_transfer (primitive : PrimitiveResults E)
    (normal : Flow.Hole ops E x h (.normal text,t)) :
    ∃ d, E x h (.normal (.primitive d),t) ∧
      ops.codec.asText (.primitive d) = some (.normal text) := by
  cases normal with
  | @normal v u _ one convert =>
    obtain ⟨d,rfl⟩ := primitive _ _ _ _ one
    have hit : Strings.toText ops u (.primitive d) = some (.normal text,t) :=
      Strings.coerce_iff.mpr convert
    change (ops.codec.asText (.primitive d)).map (fun c => (c,u)) = _ at hit
    obtain ⟨c,got,pair⟩ := Assign.map_some hit
    cases pair
    exact ⟨d,one,got⟩

theorem spans_transfer (primitive : PrimitiveResults E)
    (steps : Flow.Steps ops E xs acc h (.normal text,t)) :
    ∃ vs, Collected E xs h vs t := by
  induction xs generalizing acc h with
  | nil => cases steps; exact ⟨[],.nil⟩
  | cons head xs ih =>
    cases steps with
    | next one _ _ rest =>
      obtain ⟨_,first,_⟩ := hole_transfer primitive one
      obtain ⟨_,tail⟩ := ih rest
      exact ⟨_,.cons first tail⟩

theorem order_preserved (primitive : PrimitiveResults E)
    (steps : Flow.Evaluates ops E l h (.normal text,t)) :
    ∃ vs, Collected E l.rest h vs t ∧ vs.length + 1 = l.parts.length := by
  obtain ⟨_,_,_,_,steps⟩ := steps
  obtain ⟨_,all⟩ := spans_transfer primitive steps
  refine ⟨_,all,?_⟩
  rw [Literal.size,Literal.arguments,List.length_map,all.size]

theorem increment_primitive : PrimitiveResults Incremented := by
  intro x h v t step
  cases step
  exact ⟨_,rfl⟩

end JsProof.Test262.TemplateSteps
