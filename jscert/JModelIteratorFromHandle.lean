import JModelIteratorFromRecord

/-!
A successful prototype walk decides between identity and a fresh wrapper holding the original record. The wrapper’s heap state is computed by allocation and is unique.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConversion
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
variable {S : Type}

def expose (cfg : Config) (r : Record) : Code (Heap S) (Objects.Completion Handle) :=
  .read fun h => fetch (Lineage.contains h r.iterator cfg.iterProto) fun inherited =>
    if inherited then .done (.normal ⟨r.iterator,none⟩)
    else
      let (i,t) := h.allocate {prototype := some cfg.wrapperProto}
      .write t (.done (.normal ⟨i,some r⟩))

theorem expose_eq (cfg : Config) (r : Record) (h : Heap S) :
    effect (expose cfg r) h = Iteration.From.expose cfg h r := by
  rw [expose,effect,Flow.Linear.lookup,Iteration.From.expose]
  apply continue_eq
  intro inherited
  cases inherited <;> rfl

theorem identity_or_wrap {cfg : Config} {r : Record} {h z : Heap S} {w : Handle}
    (ran : Ends (expose cfg r) h (.normal w) z) :
    (Reach h r.iterator cfg.iterProto ∧ w.id = r.iterator ∧ w.slot = none ∧ z = h) ∨
    (¬ Reach h r.iterator cfg.iterProto) ∧ h.node w.id = none ∧
      z.node w.id = some {prototype := some cfg.wrapperProto} ∧ w.slot = some r :=
  Iteration.From.preserves (Iteration.From.exposed_iff.mp
    ((expose_eq _ _ _).symm.trans (Flow.Linear.trace_iff.mp ran)))

def run (ops : Hooks S) (cfg : Config) (v : V) : Code (Heap S) (Objects.Completion Handle) :=
  (obtainRecord ops cfg v).bind fun
    | .normal r => expose cfg r
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)

theorem run_eq (ops : Hooks S) (cfg : Config) (v : V) (h : Heap S) :
    effect (run ops cfg v) h = Iteration.From.run ops cfg h v := by
  rw [run,sequence,obtain_eq,Iteration.From.run]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal r => exact expose_eq cfg r t
  | _ => rfl

theorem run_iff {ops : Hooks S} {cfg : Config} {v : V} {h z : Heap S}
    {r : Objects.Completion Handle} :
    Ends (run ops cfg v) h r z ↔ Iteration.From.Returned ops cfg h v (r,z) := by
  rw [relation,Flow.Linear.runs_iff,run_eq,Iteration.From.run_iff]

theorem successful {ops : Hooks S} {cfg : Config} {v : V} {h z : Heap S} {w : Handle} :
    Ends (run ops cfg v) h (.normal w) z ↔ ∃ t r,
      Ends (obtainRecord ops cfg v) h (.normal r) t ∧ Ends (expose cfg r) t (.normal w) z := by
  rw [run,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,t,got,last⟩
    cases exit with
    | normal r => exact ⟨t,r,got,last⟩
    | _ => cases relation.mp last
  · rintro ⟨t,r,got,last⟩; exact ⟨.normal r,t,got,last⟩

end JsProof.JSCert.Registered.IteratorConversion
