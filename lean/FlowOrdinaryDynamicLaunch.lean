import FlowLexicalDynamicSetup
import Test262OrdinaryDynamic

/-!
Top-level declarations and expression-local bindings have different
effects. Calling a freshly compiled function creates a mapped frame.
A declaration without a call keeps the Directive Prologue value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OrdinaryDynamicComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique declare declare_eq)
open Objects (Object)
open Values (Text)
open GeneratorMeta (V key str ascii)
open FunctionAccess (Mode)
open LexicalDynamic (Frame Generated mapped freshRealm created)
open LexicalDynamicComposition (construct construct_eq generated generated_eq)
open EvalObject (put put_eq)
open OrdinaryDynamic (Report Site Scope assignment nameKey aliasKey required)
variable {A B : Type} {h t u : Object} {s : Site} {caller strict : Bool}
  {p : OrdinaryDynamic.Program} {r : Report} {aliasing : Bool}

def pack (out : Report) := (out,out.global)

def prepare (s : Site) : Code Object Unit :=
  if s.top then declare (key s.id) false else .done ()

theorem prepare_eq (s) : store (prepare s) freshRealm = OrdinaryDynamic.prepare s := by
  rw [prepare,OrdinaryDynamic.prepare]
  cases s.top with
  | true => exact declare_eq ..
  | false => rfl

def publish (s : Site) : Code Object Unit :=
  if s.top then put (key s.id) created else .done ()

theorem publish_eq (s h) :
    store (publish s) h = if s.top then LexicalDynamic.put h (key s.id) created else some h := by
  rw [publish];cases s.top with
  | false => rfl
  | true => exact put_eq ..

def launch (s : Site) (caller : Bool) (f : Generated) : Code Object Report :=
  (publish s).bind fun _ => .read fun g =>
    if s.invoke then
      (isolate (Frame.mk g (some mapped)) (ReturnFlowComposition.invoke .undef
        (generated f.body.statement))).bind fun
      | (.ok v,t) => .write t.global (.done
          {global := t.global, completion := v,
           metadata := some f.metadata,bound := some created,activation := some t})
      | _ => .blocked "unexpected throwing body"
    else .done
      {global := g,completion := if caller then str "use strict" else .undef,
       metadata := some f.metadata,bound := some created}

theorem map_enter {C : Type} (x : Option A) (k : A → Option B) (f : B → C) :
    ((x >>= k).map f) =
      (x >>= fun a => (k a).map f) := by cases x <;> rfl

theorem launch_eq (s caller f h) :
    effect (launch s caller f) h = (OrdinaryDynamic.launch s caller h f).map pack := by
  rw [launch,resume,publish_eq,OrdinaryDynamic.launch]
  cases s.top <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [map_enter]
    apply continue_eq;intro g
    rw [effect]
    cases s.invoke with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [sequence,isolate_eq,ReturnFlowComposition.invoke_eq (generated_eq _)]
      unfold LexicalDynamic.invoke
      cases ReturnFlow.invoke .undef (LexicalDynamic.dynamicBody f.body.statement)
          ⟨g,some mapped⟩ with
      | none => rfl
      | some z => obtain ⟨out,t⟩ := z;cases out <;> rfl

end JsProof.Test262.OrdinaryDynamicComposition
