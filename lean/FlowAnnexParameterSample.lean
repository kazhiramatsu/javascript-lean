import FlowAnnexParameterFrame
import FlowAnnexEvalAction
import FlowAnnexBarrierBlock
import Test262AnnexParameterSample

/-!
Script comparisons happen in place. A caller instead writes the
observed value to a snapshot slot. A writable local is assigned and
sampled before executing the block. The protected name is sampled
after the shadowing function leaves scope.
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


open AnnexEvalComposition (globals lift_store overwrite overwrite_eq count write write_eq)
open AnnexBarrierComposition (permits permits_eq execute execute_eq)
open AnnexParameter (Sample Interval)
variable {p : AnnexParameter.Program}

def assertValue (actual expected : V) : Code State Unit :=
  insist (Properties.same actual expected) count

theorem assert_eq (actual expected : V) (s : State) :
    store (assertValue actual expected) s = AnnexParameter.assertValue s actual expected := by
  rw [assertValue,AnnexParameter.assertValue]
  cases Properties.same actual expected <;> rfl

def capture (name : String) (v : V) := globals.lift id (overwrite name v)

theorem capture_eq (name : String) (v : V) (s : State) :
    store (capture name v) s = AnnexParameter.store name v s := by
  rw [capture,lift_store,overwrite_eq,AnnexParameter.store]
  dsimp only [globals,projection]
  cases AnnexEval.overwrite s.globals name v <;> rfl

def sample (o : Origin) (name : String) (lit : Literal) : Code State Unit :=
  (load o).bind fun actual =>
    match o.home with
    | .global => assertValue actual lit.value
    | .caller => capture name actual

theorem sample_eq (o : Origin) (name : String) (lit : Literal) (s : State) :
    store (sample o name lit) s = AnnexParameter.sample o name lit s := by
  rw [sample,store_bind,load_eq,AnnexParameter.sample]
  cases AnnexParameter.load o s with
  | none => rfl
  | some v =>
    cases o.home with
    | global => exact assert_eq ..
    | caller => exact capture_eq ..

theorem sample_iff : Trace (sample o name lit) s () t ↔ Sample o name lit s t := by
  rw [Trace,store_trace,sample_eq,AnnexParameter.sample_iff]

def between (p : AnnexParameter.Program) : Code State Unit :=
  (permits .f p.origin.path).bind fun mutable =>
    let second := sample p.origin p.origin.slot p.second
    let body := execute p.origin.home p.origin.path p.block p.origin.second
    if mutable then
      match p.origin with
      | .writable n =>
        (write .caller .f (num n)).bind fun _ => second.bind fun _ => body
      | _ => .blocked "only a newly writable local may be assigned"
    else body.bind fun _ => second

theorem between_eq (p : AnnexParameter.Program) (s : State) :
    store (between p) s = AnnexParameter.between p s := by
  rw [between,store_continue (permits_eq ..),AnnexParameter.between]
  dsimp only
  cases yes : AnnexBarrier.eligible p.origin.path .f with
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    exact store_after (execute_eq ..) (sample_eq _ _ _)
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    obtain ⟨n,eq⟩ := (AnnexParameter.allowed_iff _).mp (AnnexBarrier.eligible_iff.mp yes)
    rw [eq]
    apply store_after (write_eq ..)
    intro t
    exact store_after (sample_eq ..) (execute_eq _ _ _ _)

theorem between_iff : Trace (between p) s () t ↔ Interval p s t := by
  rw [Trace,store_trace,between_eq,AnnexParameter.between_iff]

end JsProof.Test262.AnnexParameterComposition
