import FlowTemporalParametersInspect

/-!
A checked row returns its environment. It may bind the allocated result
or pass it directly to the helper. The global object, prior constants and
previous heap nodes survive both cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


def row (strict : Bool) (r : Realm) (h : Helper) (s : Seed) (x : Row) (e : Env) :
    Code S Env :=
  (construct strict r s h x e).bind fun (i,v) =>
    (receive (.script strict) e i x.binding).bind fun b =>
      seq (inspect strict s h x b i v) (.done b)

theorem row_iff :
    Runs sys (row strict r h s x e) w b t ↔ Ran strict r h s x e w b t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,v⟩,u,made,tail⟩
    have constructed := construct_iff.mp made
    obtain ⟨c,init,rest⟩ := (inspected_step receive_iff).mp tail
    obtain ⟨ok,done⟩ := (inspected_unit inspect_iff).mp rest
    cases done
    obtain ⟨prior,target⟩ := received init
    exact ⟨⟨_,_,constructed,init,ok⟩,prior,target,constructed.created.2.2.2.2.2.2⟩
  · intro ok
    obtain ⟨i,v,made,got,checked⟩ := ok.performed
    exact ⟨(i,v),t,construct_iff.mpr made,
      (inspected_step receive_iff).mpr ⟨b,got,(inspected_unit inspect_iff).mpr ⟨checked,.done⟩⟩⟩

theorem row_growth (step : Ran strict r h s x e w b t) :
    t.heap.nodes.length = w.heap.nodes.length + 1 ∧
    ∃ v, t.internal w.heap.nodes.length = some v ∧ v.family = h.family ∧ v.valid = true := by
  obtain ⟨i,v,made,_⟩ := step.performed
  obtain ⟨rfl,larger,slot,_⟩ := next_index made
  exact ⟨larger,v,slot,made.numbers.2.2⟩

theorem read_result {name : String} (named : x.binding = some name)
    (run : Trace (row strict r h s x e) w b t) :
    Bound b (key name) (.object w.heap.nodes.length) ∧
    b.read (.script strict) (key name) = some (.object w.heap.nodes.length) ∧
    ∀ y, b.assign (.script strict) (key name) y = none := by
  obtain ⟨i,v,made,got,_⟩ := (row_iff.mp (TemporalWorld.trace_iff.mp run)).performed
  rw [named,(next_index made).1] at got
  cases got with
  | bound init read =>
    exact ⟨init.get,read,(TemporalDay.bound.read (.script strict) init.get).2⟩

end JsProof.Test262.TemporalParametersComposition
