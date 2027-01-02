import JModelImmutableMachine
import JModelModuleLogic
import Test262TemplateExpressionsFlow

/-!
Untagged template interpolation. A throwing expression skips coercion.
A throwing conversion skips all following expressions and concatenation.
The cooked head and every combined UTF-16 prefix must fit the model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateSubstitution
open Test262
open TemplateValues (Segment Literal)
open GeneratorMeta (V)
open Objects (Heap)
open Values (Text)
open Flow.Linear (Code effect fetch)
open AsyncMachine (Ends)
variable {A B S : Type}

abbrev Part (S T : Type) := Code (Heap S) (Objects.Completion T)
abbrev Reader (A S : Type) := A → Part S V

def proceed (x : Part S A) (k : A → Part S B) : Part S B :=
  x.bind fun
  | .normal v => k v
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem proceed_eq (x : Part S A) (k : A → Part S B) (h : Heap S) :
    effect (proceed x k) h = Objects.Outcome.after (effect x h) (fun a => effect (k a)) := by
  rw [proceed,Flow.Linear.sequence]
  cases effect x h with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c <;> rfl

def Models (read : Reader A S) (f : TemplateExpressions.Flow.Eval A S) :=
  ∀ x h, effect (read x) h = f x h

def hole (ops : Objects.Strings.Ops S) (read : Reader A S) (x : A) : Part S Text :=
  proceed (read x) fun v => .action (fun t => Objects.Strings.toText ops t v) "template conversion"

def spans (ops : Objects.Strings.Ops S) (read : Reader A S) :
    List (A × Segment) → Text → Part S Text
  | [],acc => .done (.normal acc)
  | (x,s)::xs,acc =>
    proceed (hole ops read x) fun middle => fetch s.cooked fun tail =>
      let word := acc ++ middle ++ tail
      fetch (guard (Objects.Strings.allowed word)) fun _ => spans ops read xs word

def render (ops : Objects.Strings.Ops S) (read : Reader A S) (l : Literal A) : Part S Text :=
  fetch (guard (TemplateExpressions.Flow.cook l)) fun _ =>
    fetch l.first.cooked fun head =>
      fetch (guard (Objects.Strings.allowed head)) fun _ =>
        spans ops read l.rest head

variable {read : Reader A S} {f : TemplateExpressions.Flow.Eval A S}

theorem hole_eq (ok : Models read f) (ops : Objects.Strings.Ops S) (x : A) (h : Heap S) :
    effect (hole ops read x) h = TemplateExpressions.Flow.hole ops f x h := by
  rw [hole,proceed_eq,ok,TemplateExpressions.Flow.hole]
  cases f x h with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c with
    | normal v => exact Flow.Linear.action (fun h => Objects.Strings.toText ops h v) "template conversion" t
    | _ => rfl

theorem spans_eq (ok : Models read f) (ops : Objects.Strings.Ops S) (xs : List (A × Segment))
    (acc : Text) (h : Heap S) :
    effect (spans ops read xs acc) h = TemplateExpressions.Flow.spans ops f xs acc h := by
  induction xs generalizing acc h with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨x,s⟩ := pair
    rw [spans,proceed_eq,hole_eq ok,TemplateExpressions.Flow.spans]
    cases TemplateExpressions.Flow.hole ops f x h with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      cases c with
      | normal middle =>
        dsimp only [Objects.Outcome.after,Option.bind_some,Objects.Outcome.bind]
        rw [Flow.Linear.lookup]
        refine ModuleLogic.transition rfl ?_
        intro word
        rw [Flow.Linear.lookup]
        exact ModuleLogic.transition rfl (fun _ => ih _ _)
      | _ => rfl

theorem rendered (ok : Models read f) (ops : Objects.Strings.Ops S) (l : Literal A) (h : Heap S) :
    effect (render ops read l) h = TemplateExpressions.Flow.evaluate ops f l h := by
  rw [render,Flow.Linear.lookup,TemplateExpressions.Flow.evaluate]
  refine ModuleLogic.transition rfl ?_
  intro _
  rw [Flow.Linear.lookup]
  refine ModuleLogic.transition rfl ?_
  intro head
  rw [Flow.Linear.lookup]
  exact ModuleLogic.transition rfl (fun _ => spans_eq ok _ _ _ _)


end JsProof.JSCert.Registered.TemplateSubstitution
