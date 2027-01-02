import FlowOrdinaryDynamicCompile

/-!
Direct eval in strict code introduces the declaration in a private
scope. Its value can still be assigned to a global alias. Sloppy
eval introduces a deletable global binding for the original name.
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

def prelude (aliasing : Bool) : Code Object Unit :=
  if aliasing then declare aliasKey false else .done ()

theorem prelude_eq (aliasing) :
    store (prelude aliasing) freshRealm = OrdinaryDynamic.prelude aliasing := by
  rw [prelude,OrdinaryDynamic.prelude]
  cases aliasing with
  | true => exact declare_eq ..
  | false => rfl

def introduce (strict : Bool) (v : V) : Code Object (Option V) :=
  if strict then .done (some v)
  else (declare nameKey true).bind fun _ => (put nameKey v).bind fun _ => .done none

def state (s : Scope) := (s.localBinding,s.global)

theorem introduce_eq (strict v h) :
    effect (introduce strict v) h = (OrdinaryDynamic.introduce strict h v).map state := by
  rw [introduce,OrdinaryDynamic.introduce]
  cases strict with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [resume,declare_eq,map_enter]
    apply continue_eq;intro g
    rw [resume,put_eq,map_enter];rfl

def resolve : Option V → Code Object V
  | some v => .done v
  | none => EvalObject.value nameKey

theorem resolve_eq (s : Scope) :
    effect (resolve s.localBinding) s.global = s.resolve.map fun v => (v,s.global) := by
  rw [Scope.resolve]
  cases s.localBinding with
  | some => rfl
  | none =>
    rw [resolve,EvalObject.value,effect,nameKey]
    cases s.global.own (key "__funcA") with
    | none => rfl
    | some d => cases d <;> rfl

def evalEnd (aliasing : Bool) (localBinding : Option V) : Code Object V :=
  if aliasing then (resolve localBinding).bind fun v =>
    (put aliasKey v).bind fun _ => .done v
  else .done .undef

def swap (out : Object × V) := (out.2,out.1)

theorem end_eq (aliasing) (s : Scope) :
    effect (evalEnd aliasing s.localBinding) s.global =
      (OrdinaryDynamic.evalEnd aliasing s).map swap := by
  rw [evalEnd,OrdinaryDynamic.evalEnd]
  cases aliasing with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,sequence,resolve_eq]
    cases s.resolve with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [ite_eq_left rfl]
      rw [resume,put_eq]; cases LexicalDynamic.put s.global aliasKey v <;> rfl

def projected (aliasing strict : Bool) :=
  (prelude aliasing).bind fun _ => (introduce strict created).bind (evalEnd aliasing)

theorem projected_eq (aliasing strict) :
    effect (projected aliasing strict) freshRealm =
      (OrdinaryDynamic.projected aliasing strict).map swap := by
  rw [projected,resume,prelude_eq,OrdinaryDynamic.projected,map_enter]
  apply continue_eq;intro h
  rw [sequence,introduce_eq]
  cases OrdinaryDynamic.introduce strict h created with
  | none => rfl
  | some s => exact end_eq aliasing s

theorem same_identity (strict) :
    ∃ h, Trace (projected true strict) freshRealm created h ∧
      h.own aliasKey = some (.data created true true false) ∧
      h.own nameKey = if strict then none else some (.data created true true true) := by
  obtain ⟨h,result,rest⟩ := OrdinaryDynamic.alias_return strict
  refine ⟨h,?_,rest⟩
  rw [Trace,trace_iff,projected_eq,result];rfl

end JsProof.Test262.OrdinaryDynamicComposition
