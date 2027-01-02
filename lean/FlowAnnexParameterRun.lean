import FlowAnnexParameterSample
import FlowAnnexBarrierAssertions
import Test262AnnexParameterRun

/-!
Return to the global environment before verifying either snapshot.
The writable case requires an extra GetValue on the global f, and
succeeds only when that access raises the projected ReferenceError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexParameterComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexParameter (Origin)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {o : Origin} {s t u z : State} {v : V} {strict : Bool} {name : String} {lit : Literal}


open AnnexEvalComposition (readGlobal readGlobal_eq)
open AnnexBarrierComposition (inspect inspect_eq instantiate instantiate_iff)
variable {p : AnnexParameter.Program} {m : State}

def verify (name : String) (lit : Literal) : Code State Unit :=
  (readGlobal name).bind fun actual => assertValue actual lit.value

theorem verify_eq (name : String) (lit : Literal) (s : State) :
    store (verify name lit) s = AnnexParameter.verify name lit s := by
  rw [verify,store_bind,readGlobal_eq,AnnexParameter.verify]
  cases AnnexEval.own s.globals name with
  | none => rfl
  | some x => exact assert_eq x _ _

def finish (p : AnnexParameter.Program) : Code State Unit :=
  match p.origin.home with
  | .global => .done ()
  | .caller =>
    (Flow.Linear.modify fun (s : State) => {s with locals := {}}).bind fun _ =>
      (verify "init" p.first).bind fun _ =>
        (verify p.origin.slot p.second).bind fun _ =>
          if p.extra then inspect .global .referenceError else .done ()

theorem finish_eq (p : AnnexParameter.Program) (s : State) :
    store (finish p) s = AnnexParameter.finish p s := by
  rw [finish,AnnexParameter.finish]
  cases p.origin.home with
  | global => rfl
  | caller =>
    dsimp only
    rw [store_prefix (modify_eq ..)]
    apply store_after (verify_eq ..)
    intro t
    apply store_after (verify_eq ..)
    intro u
    cases p.extra with
    | false => rfl
    | true => exact inspect_eq .global .referenceError u

theorem finish_iff :
    Trace (finish p) s () z ↔ AnnexParameter.End p s z := by
  rw [Trace,store_trace,finish_eq,AnnexParameter.finish_iff]

def body (p : AnnexParameter.Program) :=
  (seed p.origin).bind fun _ =>
    (instantiate p.origin.home p.origin.path p.block.form).bind fun _ =>
      (sample p.origin "init" p.first).bind fun _ => between p

def Stages (p : AnnexParameter.Program) (s t u m : State) :=
  Trace (seed p.origin) {} () s ∧
  Trace (instantiate p.origin.home p.origin.path p.block.form) s () t ∧
  Trace (sample p.origin "init" p.first) t () u ∧ Trace (between p) u () m

theorem stages_iff :
    Stages p s t u m ↔ AnnexParameter.Flow p s t u m := by
  have initial : Trace (seed p.origin) {} () s ↔ AnnexParameter.seed p.origin = some s := by
    rw [Trace,store_trace,seed_eq]
  rw [Stages,initial,instantiate_iff,sample_iff,between_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.start,h.setup,h.before,h.rest⟩⟩

theorem body_iff : Trace (body p) {} () m ↔ ∃ s t u, Stages p s t u m := by
  constructor
  · intro done
    obtain ⟨_,a,more⟩ := then_iff.mp done
    obtain ⟨_,b,more⟩ := then_iff.mp more
    obtain ⟨_,c,d⟩ := then_iff.mp more
    exact ⟨_,_,_,a,b,c,d⟩
  · rintro ⟨_,_,_,a,b,c,d⟩
    exact then_iff.mpr ⟨_,a,then_iff.mpr ⟨_,b,then_iff.mpr ⟨_,c,d⟩⟩⟩

def execute (p : AnnexParameter.Program) := (body p).bind fun _ => finish p

theorem execute_iff : Trace (execute p) {} () z ↔ AnnexParameter.Runs p z := by
  rw [execute,then_iff]
  constructor
  · rintro ⟨_,ran,endObs⟩
    obtain ⟨_,_,_,steps⟩ := body_iff.mp ran
    exact ⟨_,_,_,_,stages_iff.mp steps,finish_iff.mp endObs⟩
  · rintro ⟨_,_,_,_,steps,endObs⟩
    exact ⟨_,body_iff.mpr ⟨_,_,_,stages_iff.mpr steps⟩,finish_iff.mpr endObs⟩

end JsProof.Test262.AnnexParameterComposition
