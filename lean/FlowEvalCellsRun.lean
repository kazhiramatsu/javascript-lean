import FlowEvalCellsCheck

/-!
Compose the outer Script, direct eval, checks and callback without
discarding the caller's store. The error heap in the result is distinct
from the pre-call store. The latter identifies the function that ran.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}
open EvalCells (FunctionBody)
variable {f : Option FunctionBody} {d : Destination}
open EvalCells (Body Change Closure ReturnState active sameHeap)
variable {b : Body} {p : EvalCells.Program} {c : Closure} {input out : ReturnState}


open EvalCells (Evidence callId)

def guardThen {A : Type} (query : Code Store Bool) (k : Code Store A) : Code Store A :=
  query.bind fun yes => insist yes k

theorem guardThen_iff {A : Type} {query : Code Store Bool} {k : Code Store A} {yes : Bool} {a : A}
    (eq : effect query s = some (yes,s)) :
    Trace (guardThen query k) s a t ↔ yes = true ∧ Trace k s a t := by
  rw [Trace,trace_iff,guardThen,sequence,eq]
  cases yes with
  | true => exact ⟨fun ok => ⟨rfl,trace_iff.mpr ok⟩,fun ok => trace_iff.mp ok.2⟩
  | false => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩

theorem readTrace {A : Type} {k : Store → Code Store A} {a : A} :
    Trace (.read k) s a t ↔ Trace (k s) s a t :=
  Flow.VM.execution_iff.trans (Flow.Runs.read_iff.trans Flow.VM.execution_iff.symm)

def choose (p : EvalCells.Program) (escaped : Option Closure) : Code Store Closure :=
  (readValue top root "initial").bind fun initial => .read fun s =>
    require (AnnexEval.own s.script.globals "initial" = some initial) <|
      guardThen (assertion p initial) <| guardThen (assignmentCheck p) <|
        guardThen (absent top p.body.name) (callback p.body escaped)

theorem choose_iff :
    Trace (choose p out.escaped) out.store c t ↔
      ∃ a, EvalCells.readValue out.store top root "initial" = some a ∧
        AnnexEval.own out.store.script.globals "initial" = some a ∧
        EvalCells.assertion p out.store a = true ∧
        EvalCells.assignmentCheck p out.store = true ∧
        EvalCells.absent out.store top p.body.name = true ∧
        EvalCells.callback p.body out = some (c,t) := by
  rw [choose,bind_iff]
  apply exists_congr;intro a
  have cut : ∀ k : Store → Code Store Closure,
      (∃ u, Trace (readValue top root "initial") out.store a u ∧ Trace (.read k) u c t) ↔
        EvalCells.readValue out.store top root "initial" = some a ∧ Trace (k out.store) out.store c t := by
    intro k
    constructor
    · rintro ⟨u,read,ran⟩
      obtain ⟨looked,rfl⟩ := readValue_iff.mp read
      exact ⟨looked,readTrace.mp ran⟩
    · rintro ⟨read,ran⟩
      exact ⟨_,readValue_iff.mpr ⟨read,rfl⟩,readTrace.mpr ran⟩
  have check {P : Prop} [Decidable P] {k : Code Store Closure} :
      Trace (require P k) out.store c t ↔ P ∧ Trace k out.store c t :=
    Flow.VM.execution_iff.trans (require_iff.trans (and_congr Iff.rfl Flow.VM.execution_iff.symm))
  rw [cut,check,guardThen_iff (assertion_eq ..),guardThen_iff (assignmentCheck_eq ..),
    guardThen_iff (absent_eq ..)]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (trace_iff.trans (by rw [callback_eq]))))))

theorem invoke_iff : Trace (invoke c) s h t ↔
    (s.script.functions.role c.id).callable = true ∧
      EvalCells.Missing s (.frame callId :: c.chain) c.name h ∧ s = t := by
  rw [invoke,readTrace]
  cases (s.script.functions.role c.id).callable with
  | false =>
    rw [Trace,trace_iff]
    exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | true => exact missing_iff.trans (and_iff_right rfl).symm

def run (p : EvalCells.Program) : Code Store Heap :=
  (start p).bind fun _ => .read fun s =>
    (isolate (⟨s,none⟩ : ReturnState) (emit true false p.body)).bind fun
      | (.normal _,out) => .write out.store ((choose p out.escaped).bind invoke)
      | _ => .blocked "eval exception"

theorem run_iff {z : Store} :
    Trace (run p) {} h z ↔ ∃ s t u a v out c, Evidence p s t u a v out c z h := by
  rw [run,then_iff]
  constructor
  · rintro ⟨s,startup,run⟩
    rw [Trace,store_trace,start_eq] at startup
    obtain ⟨⟨completion,out⟩,state,inner,rest⟩ := bind_iff.mp
      (Flow.VM.execution_iff.mpr (Flow.Runs.read_iff.mp (Flow.VM.execution_iff.mp run)))
    obtain ⟨eval,rfl⟩ := isolate_trace.mp inner
    obtain ⟨t,u,a,v,rfl,steps⟩ := emit_iff.mp eval
    obtain ⟨c,w,chosen,call⟩ := bind_iff.mp
      (Flow.VM.execution_iff.mpr (Flow.Runs.write_iff.mp (Flow.VM.execution_iff.mp rest)))
    obtain ⟨actual,read,own,checked,second,absent,cb⟩ := choose_iff.mp chosen
    obtain ⟨callable,raised,rfl⟩ := invoke_iff.mp call
    have fixed : AnnexEval.own out.store.script.globals "initial" = some a :=
      GeneratorMeta.repack steps.retained rfl
    cases Option.some.inj (own.symm.trans fixed)
    exact ⟨s,t,u,a,v,out,c,startup,steps,read,checked,second,
      EvalCells.absent_iff.mp absent,cb,callable,raised⟩
  · rintro ⟨s,t,u,a,v,out,c,w⟩
    refine ⟨s,store_trace.mpr ((start_eq ..).trans w.prior),?_⟩
    apply Flow.VM.execution_iff.mpr
    apply Flow.Runs.read_iff.mpr
    apply Flow.VM.execution_iff.mp
    refine bind_iff.mpr ⟨(.normal v,out),s,isolate_trace.mpr
      ⟨emit_iff.mpr ⟨t,u,a,v,rfl,w.steps⟩,rfl⟩,?_⟩
    apply Flow.VM.execution_iff.mpr
    apply Flow.Runs.write_iff.mpr
    apply Flow.VM.execution_iff.mp
    exact bind_iff.mpr ⟨c,z,choose_iff.mpr ⟨a,w.read,GeneratorMeta.repack w.steps.retained rfl,
      w.checked,w.second,EvalCells.absent_iff.mpr w.unrelated,w.chosen⟩,
      invoke_iff.mpr ⟨w.callable,w.raised,rfl⟩⟩

end JsProof.Test262.EvalCellsComposition
