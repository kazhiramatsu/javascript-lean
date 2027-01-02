import FlowAnnexPropertyPrepare
import FlowClassLinearClosed
import FlowDescriptorsVerify

/-!
Import verifyProperty's complete mutation program into the projected
realm. A projection is committed only after the global alias, target
descriptor, helper status and all other heap nodes have been checked.
The intermediate descriptor store includes any deletion or restore.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open DescriptorScripts (Store)
open AnnexProperty (alias view project expectation afterProbe Probe)
variable {h : Store} {d : Option Descriptor}

theorem gate {W : Type} (p : Prop) [Decidable p] (x : Code W Unit) (s : W) :
    store (insist (decide p) x) s = ((guard p : Option Unit) >>= fun _ => store x s) := by
  by_cases ok : p
  · rw [decide_eq_true ok,AnnexProperty.permit ok]
    rfl
  · rw [decide_eq_false ok]
    unfold guard
    rw [ite_eq_right ok]
    rfl

def commit (h : Store) (d : Option Descriptor) : Code State Unit :=
  .read fun s => fetch (h.node globalId) fun g =>
    insist (decide (h.extra.invalid = false)) <|
    insist (decide (g.own (key "global") = some alias)) <|
    insist (decide (g.own (key "f") = d)) <|
    let t := {s with globals := g}
    insist (decide (h.nodes = (view t).nodes)) (.write t (.done ()))

theorem commit_eq (h : Store) (d : Option Descriptor) (s : State) :
    store (commit h d) s = project s h d := by
  rw [commit,store_read,store_fetch,project]
  apply continue_eq
  intro g
  rw [gate,gate,gate,gate]
  rfl

theorem commit_iff :
    Trace (commit h d) s () t ↔ AnnexProperty.Projection s h d t := by
  rw [Trace,store_trace,commit_eq,AnnexProperty.project_iff]

def trial (flags : Flags) (undo : Bool) (v : V) : Code Store Unit :=
  closed (Descriptors.present globalId (key "f") (flags.data v) (expectation flags) undo)

theorem trial_iff {q : Store} :
    Trace (trial flags undo v) h () q ↔
      DescriptorScripts.verifyPresent h globalId (key "f") (flags.data v)
        (expectation flags) undo = some q :=
  Flow.VM.execution_iff.trans ((closed_iff (sys := Descriptors.isolated)).trans
    (Descriptors.present_matches ..))

def probe (flags : Flags) (undo : Bool) (v : V) : Code State Unit :=
  .read fun s =>
    insist (decide (s.globals.own (key "global") = some alias)) <|
    insist (decide (s.globals.own (key "f") = some (flags.data v))) <|
    (isolate (view s) (trial flags undo v)).bind fun out =>
      commit out.2 (afterProbe flags undo v)

theorem trial_eq (flags : Flags) (undo : Bool) (v : V) (h : Store) :
    store (trial flags undo v) h = DescriptorScripts.verifyPresent h globalId (key "f")
      (flags.data v) (expectation flags) undo := by
  have iff (q : Store) := (store_trace (x := trial flags undo v) (s := h) (t := q)).symm.trans
    trial_iff
  cases left : store (trial flags undo v) h with
  | some q => exact ((iff q).mp left).symm
  | none =>
    cases right : DescriptorScripts.verifyPresent h globalId (key "f")
      (flags.data v) (expectation flags) undo with
    | none => rfl
    | some q => cases left.symm.trans ((iff q).mpr right)

theorem probe_eq (flags : Flags) (undo : Bool) (v : V) (s : State) :
    store (probe flags undo v) s = AnnexProperty.probe flags undo v s := by
  rw [probe,store_read,gate,gate,AnnexProperty.probe]
  apply continue_eq
  intro _
  apply continue_eq
  intro _
  rw [store_bind,isolate_eq,store_effect,trial_eq]
  cases DescriptorScripts.verifyPresent (view s) globalId (key "f")
      (flags.data v) (expectation flags) undo with
  | none => rfl
  | some q => exact commit_eq q _ s

theorem probe_iff : Trace (probe flags undo v) s () t ↔ Probe flags undo v s t := by
  rw [Trace,store_trace,probe_eq,AnnexProperty.probe_iff]

end JsProof.Test262.AnnexPropertyComposition
