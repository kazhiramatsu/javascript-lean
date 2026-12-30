import Test262StringIndexHooksMethods

/-! A receiver string and one object-valued argument. The original
omitted position stays absent. Compare normal numeric answers and
the exact constructor of a caught user exception. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringIndexHooks
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open DataViewPrimitive (Log ResultHeap Reply Exception noGetter read record raise)

inductive Role where
  | needle
  | offset (needle : Text)
  deriving Lean.ToExpr

def Role.arguments : Role → List Objects.Value
  | .needle => [.object 0]
  | .offset s => [text s,.object 0]

def Role.hint : Role → Conversion.Hint
  | .needle => .string
  | .offset _ => .number

inductive Want where
  | index (n : Int)
  | native
  | custom
  deriving Lean.ToExpr

structure Test where
  receiver : Text
  role : Role
  fields : Hooks
  expected : Want
  deriving Lean.ToExpr

def Test.plan (q : Test) :=
  Strings.Search.plan .indexOf (text q.receiver) q.role.arguments

def Test.run (q : Test) := q.plan.run (ops q.fields) (realm q.fields)

theorem string_hint (s : Text) (p : Hooks) (w : Want) :
    (Test.mk s .needle p w).plan =
      .ask (.text (text s)) (fun r =>
        .ask (.text (.object 0)) (fun v => Strings.Search.position .indexOf r v .undef)) := rfl

theorem number_hint (s needle : Text) (p : Hooks) (w : Want) :
    (Test.mk s (.offset needle) p w).plan =
      .ask (.text (text s)) (fun r =>
        .ask (.text (text needle)) (fun v => .ask (.number (.object 0)) (fun pos =>
          .done (Strings.Search.answer r v pos .indexOf)))) := rfl

def agrees (h : ResultHeap) : Want → Objects.Completion Datum → Bool
  | .index n,.normal (.number x) => x.sameValue (.ofInt n)
  | .native,.typeError => true
  | .custom,.throwValue (.object i) =>
    decide (DataViewPrimitive.actualCtor h i = some Exception.custom.ctor)
  | _,_ => false

inductive Agrees (h : ResultHeap) : Want → Objects.Completion Datum → Prop where
  | index : x.sameValue (.ofInt n) = true → Agrees h (.index n) (.normal (.number x))
  | native : Agrees h .native .typeError
  | custom : Get noGetter h i DataViewPrimitive.constructorKey (.object i) 2
      (.normal (.object Exception.custom.ctor),after) → Agrees h .custom (.throwValue (.object i))

theorem agreed (ok : agrees h w v = true) : Agrees h w v := by
  unfold agrees at ok
  split at ok
  next => exact .index ok
  next => exact .native
  next =>
    obtain ⟨_,read⟩ := DataViewPrimitive.ctor_iff.mp (of_decide_eq_true ok)
    exact .custom read
  next => cases ok

end JsProof.Test262.StringIndexHooks
