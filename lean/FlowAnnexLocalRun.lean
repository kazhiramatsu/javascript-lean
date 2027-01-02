import FlowAnnexLocalSequence
import FlowAnnexLocalDuplicate
import FlowAnnexLocalNested
import FlowAnnexLocalGlobal

/-!
The final ordinary or global store is exposed to continuations.
Projecting that store away recovers exactly the previous list of
successful observations and exception kinds. The empty list in the
duplicate case still requires a completed declaration operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexLocal (Record Output Rejection Topic)
variable {topic : Topic} {out : Output}
inductive Terminal where
  | ordinary (s : State)
  | host (s : Record)

def blank := Terminal.ordinary {}

def readings (op : Code State (List V)) : Code Terminal Output :=
  (isolate {} op).bind fun (vs,t) => .write (.ordinary t) (.done ⟨vs,[]⟩)

def errors (op : Code Record (List Rejection)) : Code Terminal Output :=
  (isolate fresh op).bind fun (es,t) => .write (.host t) (.done ⟨[],es⟩)

theorem readings_iff {op : Code State (List V)} {last : Terminal} :
    Trace (readings op) blank out last ↔
      ∃ values t, Trace op {} values t ∧ out = ⟨values,[]⟩ ∧ last = .ordinary t := by
  rw [readings,bind_iff]
  constructor
  · rintro ⟨⟨items,t⟩,w,act,done⟩
    have eq : (⟨items,[]⟩,Terminal.ordinary t) = (out,last) := Option.some.inj (trace_iff.mp done)
    exact ⟨_,_,(isolate_trace.mp act).1,Prod.mk.inj eq.symm⟩
  · rintro ⟨_,_,act,rfl,rfl⟩
    exact ⟨_,_,isolate_trace.mpr ⟨act,rfl⟩,trace_iff.mpr rfl⟩

theorem errors_iff {op : Code Record (List Rejection)} {last : Terminal} :
    Trace (errors op) blank out last ↔
      ∃ es t, Trace op fresh es t ∧ out = ⟨[],es⟩ ∧ last = .host t := by
  rw [errors,bind_iff]
  constructor
  · rintro ⟨⟨items,t⟩,w,act,done⟩
    have eq : (⟨[],items⟩,Terminal.host t) = (out,last) := Option.some.inj (trace_iff.mp done)
    exact ⟨_,_,(isolate_trace.mp act).1,Prod.mk.inj eq.symm⟩
  · rintro ⟨_,_,act,rfl,rfl⟩
    exact ⟨_,_,isolate_trace.mpr ⟨act,rfl⟩,trace_iff.mpr rfl⟩

def run : Topic → Code Terminal Output
  | .arguments n => readings (argumentSequence n)
  | .enclosed a b => readings (nested false a b)
  | .guarded form => readings (guarded form)
  | .duplicate selection => readings ((doubleBlock selection).bind fun _ => .done [])
  | .collision raw => errors (hostScript raw)

theorem ready (ok : topic.valid) : ∃ t, Trace (run topic) blank topic.model t := by
  cases topic with
  | arguments n =>
    exact ⟨_,readings_iff.mpr ⟨_,_,trace_iff.mpr (sequence_eq n {}),rfl,rfl⟩⟩
  | enclosed a b =>
    exact ⟨_,readings_iff.mpr ⟨_,_,trace_iff.mpr (nested_eq a b),rfl,rfl⟩⟩
  | guarded form =>
    obtain ⟨_,_,eq,_⟩ := guarded_eq form
    exact ⟨_,readings_iff.mpr ⟨_,_,trace_iff.mpr eq,rfl,rfl⟩⟩
  | duplicate selection =>
    have act := store_trace.mpr ((double_eq selection {}).trans (AnnexLocal.no_alias selection {}).1)
    exact ⟨_,readings_iff.mpr ⟨_,_,then_iff.mpr ⟨_,act,done_iff.mpr ⟨rfl,rfl⟩⟩,rfl,rfl⟩⟩
  | collision raw =>
    exact ⟨_,errors_iff.mpr ⟨_,_,script_iff.mpr ⟨ok,rfl,rfl⟩,rfl,rfl⟩⟩

theorem valid {t : Terminal} (done : Trace (run topic) blank out t) : topic.valid := by
  cases topic with
  | collision raw =>
    obtain ⟨_,_,ran,_⟩ := errors_iff.mp done
    exact (script_iff.mp ran).1
  | _ => trivial

theorem observed_iff : (∃ t, Trace (run topic) blank out t) ↔ topic.valid ∧ topic.model = out := by
  constructor
  · rintro ⟨_,done⟩
    have allowed := valid done
    obtain ⟨_,witness⟩ := ready allowed
    exact ⟨allowed,(AnnexEvalComposition.unique witness done).1⟩
  · rintro ⟨ok,rfl⟩
    exact ready ok

theorem run_iff :
    (∃ t, Trace (run topic) blank out t) ↔ AnnexLocal.execute topic = some out :=
  observed_iff.trans (AnnexLocal.execute_iff topic).symm

end JsProof.Test262.AnnexLocalComposition
