import FlowAnnexGlobalSetup
import FlowAnnexPropertyHeap

/-!
Run the full descriptor helper. The returned heap must agree with
each expected field and with the complete projected node list. The
state is recovered from the executed helper's actual global node.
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


open AnnexPropertyComposition (gate trial trial_eq)
open AnnexGlobal (alias checked clean Verified)
open DescriptorScripts (Store)
variable {h : Store}

def recover (d : Flags) (undo : Bool) (v : V) (h : Store) : Code State Unit :=
  .read fun s =>
    let expected := checked d undo s
    insist (decide (h.extra.invalid = false)) <|
    insist (decide (h.nodes = (view expected).nodes)) <|
    fetch (h.node globalId) fun g =>
      insist (decide (g = expected.globals)) <|
      insist (decide (g.own (key "global") = some alias)) <|
      insist (decide (g.own (key "f") = afterProbe d undo v)) <|
      .write {s with globals := g} (.done ())

theorem test_iff {P : Prop} [Decidable P] {x : Code State Unit} :
    Trace (insist (decide P) x) s () t ↔ P ∧ Trace x s () t := by
  by_cases yes : P
  · rw [decide_eq_true yes]
    exact ⟨fun h => ⟨yes,h⟩,fun h => h.2⟩
  · rw [decide_eq_false yes]
    constructor
    · intro h;cases Flow.VM.execution_iff.mp h
    · exact fun h => False.elim (yes h.1)

theorem read_iff {A : Type} {k : State → Code State A} {a : A} :
    Trace (.read k) s a t ↔ Trace (k s) s a t :=
  Flow.VM.execution_iff.trans (Flow.Runs.read_iff.trans Flow.VM.execution_iff.symm)

theorem recover_iff :
    Trace (recover d undo v h) s () t ↔
    t = checked d undo s ∧ h.extra.invalid = false ∧ h.nodes = (view t).nodes ∧
    h.node globalId = some t.globals ∧ clean t ∧
    t.globals.own (key "f") = afterProbe d undo v := by
  have unchanged :
      {s with globals := (checked d undo s).globals} = checked d undo s := by
    unfold checked
    cases undo || !d.configurable <;> rfl
  unfold recover
  rw [read_iff]
  dsimp only
  rw [test_iff,test_iff]
  constructor
  · rintro ⟨valid,nodes,rest⟩
    cases node : h.node globalId with
    | none => rw [node] at rest;cases Flow.VM.execution_iff.mp rest
    | some g =>
      rw [node,fetch,test_iff,test_iff,test_iff] at rest
      obtain ⟨rfl,a,b,done⟩ := rest
      rw [Trace,store_trace,store_write,unchanged] at done
      have same : checked d undo s = t := Option.some.inj done
      subst t
      exact ⟨rfl,valid,nodes,rfl,a,b⟩
  · rintro ⟨rfl,valid,nodes,node,a,b⟩
    refine ⟨valid,nodes,?_⟩
    rw [node,fetch,test_iff,test_iff,test_iff]
    refine ⟨rfl,a,b,?_⟩
    rw [unchanged]
    exact trace_iff.mpr rfl

def verify (d : Flags) (undo : Bool) (v : V) : Code State Unit :=
  .read fun s =>
    insist (decide (s.globals.own (key "global") = some alias)) <|
    insist (decide (s.globals.own (key "f") = some (d.data v))) <|
      (isolate (view s) (trial d undo v)).bind fun out => recover d undo v out.2

theorem verify_iff : Trace (verify d undo v) s () t ↔ Verified d undo v s t := by
  rw [verify,read_iff]
  rw [test_iff,test_iff,bind_iff]
  constructor
  · rintro ⟨ref,init,⟨⟨⟩,h⟩,_,first,last⟩
    obtain ⟨ran,rfl⟩ := isolate_trace.mp first
    obtain ⟨eq,valid,nodes,node,ref',slot⟩ := recover_iff.mp last
    exact ⟨ref,init,eq,⟨_,AnnexPropertyComposition.trial_iff.mp ran,valid,nodes,node⟩,ref',slot⟩
  · intro ok
    obtain ⟨h,ran,valid,nodes,node⟩ := ok.ran
    exact ⟨ok.before,ok.original,((),h),s,isolate_trace.mpr
      ⟨AnnexPropertyComposition.trial_iff.mpr ran,rfl⟩,
      recover_iff.mpr ⟨ok.result,valid,nodes,node,ok.after,ok.slot⟩⟩

end JsProof.Test262.AnnexGlobalComposition
