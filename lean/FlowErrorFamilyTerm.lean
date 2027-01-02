import FlowErrorFamilyInspect

/-!
Terms evaluate left to right. In particular an ancestry test runs its
second expression on the first expression's resulting realm, then
starts the prototype walk from the second object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

def term : Term → Code World V
  | .datum d => .done (.primitive d)
  | .ref name => findName name
  | .make construct name msg => invoke name construct msg
  | .field e name =>
    (term e).bind fun
      | .object j => data j (key name)
      | _ => .blocked "field on a nonobject"
  | .inspect test e => (term e).bind (inspect test)
  | .owns e k =>
    (term e).bind fun
      | .object j => (owns j k).bind fun b => .done (flag b)
      | _ => .blocked "ownership on a nonobject"
  | .ancestor a b =>
    (term a).bind fun
      | .object goal =>
        (term b).bind fun
          | .object j => (ancestor goal j 12).bind fun hit => .done (flag hit)
          | _ => .blocked "ancestry requires an object"
      | _ => .blocked "ancestry requires an object prototype"

theorem term_eq (e : Term) (h : World) :
    effect (term e) h = e.eval h := by
  induction e generalizing h with
  | datum => rfl
  | ref name =>
    rw [term,findName_eq,Term.eval]
    cases h.read name <;> rfl
  | make => exact invoke_eq ..
  | field e name ih =>
    rw [term,sequence,ih,Term.eval]
    apply continue_eq
    rintro ⟨a,u⟩
    cases a with
    | object j =>
      dsimp only
      rw [data_eq]
      cases u.data j (key name) <;> rfl
    | _ => rfl
  | inspect test e ih =>
    rw [term,sequence,ih,Term.eval]
    apply continue_eq
    rintro ⟨a,u⟩
    dsimp only
    rw [inspect_eq]
    cases u.inspect test a <;> rfl
  | owns e k ih =>
    rw [term,sequence,ih,Term.eval]
    apply continue_eq
    rintro ⟨a,u⟩
    cases a with
    | object =>
      apply feed (owns_eq ..)
      intro _
      rfl
    | _ => rfl
  | ancestor a b ha hb =>
    rw [term,sequence,ha,Term.eval]
    apply continue_eq
    rintro ⟨obj,u⟩
    cases obj with
    | object =>
      dsimp only
      rw [sequence,hb]
      apply continue_eq
      rintro ⟨y,w⟩
      cases y with
      | object =>
        apply feed (ancestor_eq ..)
        intro _
        rfl
      | _ => rfl
    | _ => rfl

theorem term_iff {e : Term} :
    Trace (term e) s v t ↔ e.eval s = some (v,t) := by
  rw [Trace,trace_iff,term_eq]

end JsProof.Test262.ErrorFamilyComposition
