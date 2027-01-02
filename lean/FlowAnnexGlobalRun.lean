import FlowAnnexGlobalPublish
import FlowAnnexPropertyObserve
import Test262AnnexGlobalRun

/-!
After publication, a hidden configurable property must be read,
called and checked a second time. A nonconfigurable one requires only
the second check. A direct declaration ends immediately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexGlobalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexProperty (Initial self view expectation afterProbe)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u z out : State} {v : V} {strict flag undo : Bool}
  {d : Flags} {b : Block} {k : Initial}


open AnnexPropertyComposition (observe observe_iff)
open AnnexGlobal (flags)
open AnnexEvalComposition (get get_eq invoke invoke_eq)
variable {p : AnnexGlobal.Program}

theorem verify_eq (d : Flags) (undo : Bool) (v : V) (s : State) :
    store (verify d undo v) s = AnnexGlobal.verify d undo v s := by
  have iff (t : State) := (store_trace (x := verify d undo v) (s := s) (t := t)).symm.trans
    (verify_iff.trans AnnexGlobal.verify_iff.symm)
  cases left : store (verify d undo v) s with
  | some q => exact ((iff q).mp left).symm
  | none =>
    cases right : AnnexGlobal.verify d undo v s with
    | none => rfl
    | some q => cases left.symm.trans ((iff q).mpr right)

def finish (p : AnnexGlobal.Program) : Code State Unit :=
  match p.initial,p.last with
  | .fresh,none => .done ()
  | .fixed,none =>
    (get .global .f).bind fun v => verify (flags .fixed) false v
  | .hidden,some expected =>
    (get .global .f).bind fun v =>
      (invoke v).bind fun result =>
        insist (Properties.same result expected.value) (verify (flags .hidden) false v)
  | _,_ => .blocked "wrong final checks for this descriptor"

theorem finish_eq (p : AnnexGlobal.Program) (s : State) :
    store (finish p) s = AnnexGlobal.finish p s := by
  rw [finish,AnnexGlobal.finish]
  cases p.initial <;> cases p.last <;> try rfl
  · dsimp only
    rw [store_bind,get_eq]
    cases AnnexEval.get s .global .f with
    | none => rfl
    | some v => exact verify_eq (flags .fixed) false v s
  · dsimp only
    rw [store_bind,get_eq]
    cases AnnexEval.get s .global .f with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [store_bind,invoke_eq]
      cases AnnexEval.invoke s v with
      | none => rfl
      | some result =>
        dsimp only [Bind.bind,Option.bind,Option.map]
        rw [store_test,verify_eq];rfl

theorem finish_iff :
    Trace (finish p) s () t ↔ AnnexGlobal.Finished p s t := by
  rw [Trace,store_trace,finish_eq,AnnexGlobal.finish_iff]

def execute (p : AnnexGlobal.Program) : Code State Unit :=
  (setup p.initial p.block.form).bind fun _ =>
    (observe p.expected).bind fun _ =>
      (verify (flags p.initial) p.initial.prior p.initial.value).bind fun _ =>
        (activate p.initial p.block.form).bind fun _ =>
          (publish p.block).bind fun _ => finish p

def Stages (p : AnnexGlobal.Program) (s t u z out : State) :=
  Trace (setup p.initial p.block.form) {} () s ∧
  Trace (observe p.expected) s () s ∧
  Trace (verify (flags p.initial) p.initial.prior p.initial.value) s () t ∧
  Trace (activate p.initial p.block.form) t () u ∧
  Trace (publish p.block) u () z ∧ Trace (finish p) z () out

theorem stages_iff : Stages p s t u z out ↔ AnnexGlobal.Steps p s t u z out := by
  have outer : Trace (setup p.initial p.block.form) {} () s ↔
      AnnexGlobal.setup p.initial p.block.form = some s := by
    rw [Trace,store_trace,setup_eq]
  have next : Trace (activate p.initial p.block.form) t () u ↔
      AnnexGlobal.activate p.initial p.block.form t = some u := by
    rw [Trace,store_trace,activate_eq]
  rw [Stages,outer,observe_iff,verify_iff,next,publish_iff,finish_iff]
  exact ⟨fun ⟨a,⟨b,_⟩,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.outer,⟨h.read,rfl⟩,h.helper,h.next,h.publication,h.last⟩⟩

theorem execute_stages : Trace (execute p) {} () out ↔ ∃ s t u z, Stages p s t u z out := by
  constructor
  · intro done
    obtain ⟨_,a,rest⟩ := then_iff.mp done
    obtain ⟨_,b,rest⟩ := then_iff.mp rest
    cases (observe_iff.mp b).2
    obtain ⟨_,c,rest⟩ := then_iff.mp rest
    obtain ⟨_,d,rest⟩ := then_iff.mp rest
    obtain ⟨_,e,f⟩ := then_iff.mp rest
    exact ⟨_,_,_,_,a,b,c,d,e,f⟩
  · rintro ⟨_,_,_,_,a,b,c,d,e,f⟩
    exact then_iff.mpr ⟨_,a,then_iff.mpr ⟨_,b,then_iff.mpr ⟨_,c,
      then_iff.mpr ⟨_,d,then_iff.mpr ⟨_,e,f⟩⟩⟩⟩⟩

theorem execute_iff : Trace (execute p) {} () out ↔ AnnexGlobal.Runs p out :=
  execute_stages.trans (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => stages_iff)

end JsProof.Test262.AnnexGlobalComposition
