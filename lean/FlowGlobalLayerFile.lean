import FlowGlobalLayerArray
import FlowGlobalLayerBody

/-!
Retain complete ordinary or nested-script syntax. Each branch
runs the corresponding plan and checks the expected literals. For
assignments the exact natural-number comparisons are stronger than
equality after conversion of unrestricted literals to Number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

open GlobalLayer (realm arrayHeap arrayDescriptor EachRead approved required lex parse)
variable {src : String}

def Observed (mode : Option Bool) (strict : Bool) (p : Script) : Prop :=
  required mode strict ∧
  match p with
  | .shadow => mode = none ∧
      ∃ j h, Trace (shadow strict) realm h (after j) ∧
        IntrinsicOwn.Fresh arrayHeap h 0 j arrayDescriptor ∧ EachRead h j ∧
        Trace (load strict GlobalLayer.arrayKey) (after j) .undef (after j)
  | .remove nested => mode = some false ∧ strict = false ∧
      Trace (body strict nested .eliminate) blank () (finish .eliminate nested)
  | .writes nested x y z u v expectedY expectedZ expectedV =>
    let act := Body.assign x y z u v
    mode = none ∧ y = expectedY ∧ z = expectedZ ∧ v = expectedV ∧
      Trace (body strict nested act) blank () (finish act nested)

theorem evaluated (selected : required mode strict) (ok : approved mode p = true) :
    Observed mode strict p := by
  refine ⟨selected,?_⟩
  cases p with
  | shadow =>
    have eq : mode = none := by cases mode <;> first | rfl | cases ok
    exact ⟨eq,shadow_ok strict⟩
  | remove nested =>
    have m : mode = some false := of_decide_eq_true ok
    rw [m] at selected
    have eq := Option.some.inj (selected.resolve_left (by intro h;cases h)).symm
    subst strict
    exact ⟨m,rfl,store_trace.mpr (body_ok (GlobalLayer.elimination nested))⟩
  | writes nested x y z u v expectedY expectedZ expectedV =>
    obtain ⟨m,i,j,k⟩ := of_decide_eq_true ok
    exact ⟨m,i,j,k,store_trace.mpr (body_ok (GlobalLayer.assignments ..))⟩

theorem observed_iff : Observed mode strict p ↔ GlobalLayer.Observed mode strict p := by
  refine ⟨fun ok => GlobalLayer.evaluated ok.1 ?_,fun ok => evaluated ok.2.1 ok.1⟩
  have run := ok.2
  cases p with
  | shadow => exact Option.isNone_iff_eq_none.mpr run.1
  | remove => exact decide_eq_true run.1
  | writes => exact decide_eq_true ⟨run.1,run.2.1,run.2.2.1,run.2.2.2.1⟩

def Pass (mode : Option Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode strict p

theorem pass_iff : Pass mode strict src ↔ GlobalLayer.Pass mode strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => observed_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (selected : required mode strict) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated selected ok⟩

theorem Pass.replay (ok : Pass mode strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧
    approved mode p = true ∧ required mode strict :=
  (pass_iff.mp ok).replay

end JsProof.Test262.GlobalLayerComposition
