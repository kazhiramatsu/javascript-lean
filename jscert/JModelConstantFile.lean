import JModelConstantProbe
import JModelPipeline

/-!
Decode the source and locate the intrinsic by the requested path.
Quantify over address maps, heaps and call implementations. Exhibit
an actual probe on the representative to exclude an empty premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ConstantHelper
open Test262 Test262.Constants Objects
open PropertyComposition (Invocation)
open Flow (Runs Plan)
variable {S : Type} {sys : Flow.System (Heap S) PropertyComposition.Invocation Unit} {call : Calls S}
  {ids : Addresses} {h t : Heap S} {o : Object} {k : Key}
  {site : Constants.Site} {statement : Constants.Statement}
  {strict : Bool} {input src : String}

def scriptCode (call : Calls S) (ids : Addresses) (input : String) :
    PropertyComposition.Code S :=
  (decode Values.Source.lexAll Constants.parse input).bind fun statements =>
    match statements with
    | [one] => match Constants.lookup one with
      | some found => probe call ids found one.base.key
      | none => .blocked "Unknown intrinsic property."
    | _ => .blocked "Expected a single property assertion."

theorem enter {ts : Values.Source.Tokens}
    (read : Values.Source.lexAll input = .ok ts)
    (parsed : Constants.parse ts = some [statement])
    (found : Constants.lookup statement = some site) :
    Runs sys (scriptCode call ids input) h () t ↔
      Runs sys (probe call ids site statement.base.key) h () t := by
  rw [scriptCode,Runs.bind_iff]
  constructor
  · rintro ⟨ss,u,front,run⟩
    obtain ⟨_,lex,parse,rfl⟩ := decode_iff.mp front
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    simp only [found] at run
    exact run
  · intro run
    refine ⟨_,_,decode_iff.mpr ⟨ts,read,parsed,rfl⟩,?_⟩
    simp only [found]
    exact run

def Executes (statement : Constants.Statement) (site : Constants.Site) (input : String) :=
  ∀ (S : Type) (sys : Flow.System (Heap S) PropertyComposition.Invocation Unit) (call : Calls S)
    (ids : Addresses) (h : Heap S) (o : Object),
    h.node (ids site.holder) = some o → o.own statement.base.key = some (site.descriptor ids) →
    Runs sys (scriptCode call ids input) h () (after h ids site o statement.base.key)

theorem realized (valid : Executes statement site input)
    (sys : Flow.System (Heap Unit) PropertyComposition.Invocation Unit) (call : Calls Unit) :
    ∃ last, Runs sys (scriptCode call site.address input) (representative statement site) () last := by
  let o : Object := {properties := [(statement.base.key,site.descriptor site.address)]}
  refine ⟨_,valid Unit sys call site.address _ o ?_ ?_⟩
  · rw [Site.address,ite_eq_left rfl]
    rfl
  · exact Object.own_put ({} : Object) statement.base.key (site.descriptor site.address)

def Source (strict : Bool) (src : String) :=
  ∃ header input ts statement site, src = script strict (header ++ input) ∧
    headerOK header = true ∧ Values.Source.lexAll input = .ok ts ∧
    Constants.parse ts = some [statement] ∧ Constants.lookup statement = some site ∧
    Constants.Matches statement site ∧ Executes statement site input

theorem file : Constants.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,_,⟨header,input,eq,valid,read⟩,parsed,_,completed⟩
    cases completed with
    | single normal =>
      obtain ⟨site,found,matched,run⟩ := normal
      refine ⟨header,input,ts,_,site,eq,valid,read,parsed,found,matched,?_⟩
      intro S sys call ids h o node own
      exact (enter read parsed found).mpr (invoke run node own)
  · rintro ⟨header,input,ts,statement,site,eq,valid,read,parsed,found,matched,run⟩
    refine ⟨ts,_,⟨header,input,eq,valid,read⟩,parsed,List.cons_ne_nil _ _,
      .single ⟨site,found,matched,?_⟩⟩
    intro S call h ids o node own
    let sys : Flow.System (Heap S) PropertyComposition.Invocation Unit := Flow.plain (fun _ => .done ())
    exact (probe_iff (sys := sys)).mp
      ⟨_,(enter read parsed found).mp (run S sys call ids h o node own)⟩

end JsProof.JSCert.Registered.ConstantHelper
