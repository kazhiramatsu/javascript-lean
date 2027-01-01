import FlowTemporalParametersFields

/-!
Read the installed payload, verify the object tag, evaluate the helper's
arguments in the updated environment and compare their raw values before
invoking the field checks. A sign change on zero must remain observable.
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


open TemporalDeltaComposition (stored slot_step)

def inspect (strict : Bool) (s : Seed) (h : Helper) (x : Row)
    (e : Env) (i : ObjectId) (v : Payload) : Code S Unit :=
  seq (stored i v) <| seq (expectObject x.objectCheck i) <|
    (arguments (.script strict) e s x.fields).bind fun raw =>
      seq (ensure (decide (raw = (expected s x).map Literal.value))) <|
      seq (fields v h (expected s x) x.referenceYear) (calendar x.calendarCheck v)

theorem inspect_iff :
    Runs sys (inspect strict s h x e i v) w () t ↔ Inspected strict s h x e w i v ∧ w = t := by
  rw [inspect,slot_step,inspected_unit object_iff,Runs.bind_iff]
  constructor
  · rintro ⟨slot,tag,_,_,eval,run⟩
    obtain ⟨args,rfl,rfl⟩ := arguments_iff.mp eval
    rw [test_step,decide_eq_true_eq,inspected_unit fields_iff,calendar_iff] at run
    exact ⟨⟨slot,tag,args,run.1,run.2.1,run.2.2.1⟩,run.2.2.2⟩
  · rintro ⟨ok,rfl⟩
    refine ⟨ok.slot,ok.objectType,_,_,arguments_iff.mpr ⟨ok.arguments,rfl,rfl⟩,?_⟩
    rw [test_step,decide_eq_true_eq,inspected_unit fields_iff,calendar_iff]
    exact ⟨ok.values,ok.observation,ok.calendar,rfl⟩

theorem negative_zero_rejected {name : Option String} {args : Terms} {year : Option Int}
    {objectCheck calendarCheck : Bool} {rest : List Atom} :
    ¬ Runs sys (inspect strict s h
      ⟨name,args,⟨false,.negZero::rest⟩,year,objectCheck,calendarCheck⟩ e i v) w () t := by
  intro run
  have bad := (inspect_iff.mp run).1.values
  cases bad

end JsProof.Test262.TemporalParametersComposition
