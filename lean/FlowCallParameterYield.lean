import FlowCallParameterDrive

/-!
The outer generator is initially suspended. Its next operation invokes
an ordinary function whose parameter grammar allows yield as a name
only in the absence of both strictness and the generator parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallParameterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region parameters variables globals)
open ParameterScopeComposition (dispatch dispatch_eq read read_eq put put_eq assign assign_eq
  resolve resolve_eq invoke invoke_eq deliver deliver_eq save save_eq mapped on_store)
open Values (Datum Text)
open CallParameter (Form Activation Output firstName lastName route initializer seed slot interval)
open CallParameter.Rest (remainder first finalState)
variable {s t : Store} {x y : Activation} {v w : Datum} {form : Form}
  {early request : Bool}
variable {i j : Iter} {out : Output} {outer inner : Datum}
open CallParameter.Identifier (root valid)
variable {declared : Bool}

def defaultValue (strict generator : Bool) (actual : Datum) : Code Store Cell :=
  insist (valid strict generator) <|
    if actual = .undef then read "yield" parameters else .done (.value actual)

theorem default_eq (strict generator v s) :
    effect (defaultValue strict generator v) s =
      (CallParameter.Identifier.defaultValue strict generator s v).map fun a => (a,s) := by
  rw [defaultValue,CallParameter.Identifier.defaultValue]
  cases valid strict generator with
  | false => rfl
  | true =>
    by_cases absent : v = .undef
    · subst v;exact read_eq ..
    · rw [ite_eq_right absent,ite_eq_right absent];rfl

theorem forbidden (v s) :
    effect (defaultValue false true v) s = none ∧
    effect (defaultValue true false v) s = none := ⟨rfl,rfl⟩

def nested (declared : Bool) : Code Store Unit :=
  let f := if declared then Form.decl false else Form.expr false
  (dispatch f.target none).bind fun ticket =>
    fetch ticket.input fun v =>
    (put .parameter "x" none).bind fun _ =>
    (defaultValue false f.resume v).bind fun bound =>
    (put .parameter "x" (some bound)).bind fun _ =>
    (deliver f.target.status false).bind fun _ =>
    (read "x" variables).bind fun item => assign "paramValue" variables item

theorem nested_eq (declared s) :
    store (nested declared) s = CallParameter.Identifier.nested declared s := by
  unfold nested CallParameter.Identifier.nested
  generalize (if declared then Form.decl false else Form.expr false) = f
  dsimp only
  rw [store_bind,dispatch_eq]
  cases f.target.ticket none with
  | none => rfl
  | some ticket =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    apply store_lookup;intro v
    rw [store_then,put_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [store_bind,default_eq]
    cases CallParameter.Identifier.defaultValue false f.resume (s.put .parameter "x" none) v with
    | none => rfl
    | some bound =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [store_then,put_eq]
      dsimp only [Bind.bind,Option.bind]
      rw [store_then,deliver_eq]
      apply continue_eq;intro t
      rw [store_bind,read_eq]
      cases t.read "x" variables with
      | none => rfl
      | some => exact assign_eq ..

def next (declared request : Bool) : Code Store Datum :=
  (dispatch (Form.decl true).target none).bind fun ticket =>
    match ticket.args with
    | [] => (deliver (Form.decl true).target.status request).bind fun _ =>
      (nested declared).bind fun _ =>
      (read "paramValue" globals).bind fun
        | .value value => .done value
        | _ => .blocked "missing ordinary result"
    | _ => .blocked "unexpected generator arguments"

theorem next_eq (declared request v) :
    effect (next declared request) (root v) =
      (CallParameter.Identifier.next declared request v).map fun result =>
        (result, ((root v).put .parameter "x" none).put .parameter "x" (some (.value v))
          |>.put .global "paramValue" (some (.value v))) := by
  cases request <;> cases declared <;> rfl

theorem next_iff :
    (∃ u, Trace (next declared request) (root v) w u) ↔
      CallParameter.Identifier.next declared request v = some w := by
  constructor
  · rintro ⟨u,ran⟩
    rw [Trace,trace_iff,next_eq] at ran
    cases hit : CallParameter.Identifier.next declared request v <;> rw [hit] at ran
    all_goals cases ran <;> rfl
  · intro ran
    refine ⟨((root v).put .parameter "x" none).put .parameter "x" (some (.value v))
      |>.put .global "paramValue" (some (.value v)),?_⟩
    rw [Trace,trace_iff,next_eq,ran];rfl

end JsProof.Test262.CallParameterComposition
