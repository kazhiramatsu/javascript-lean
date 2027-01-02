import FlowEvalVisibilityObserve
import Test262EvalVisibility

/-!
Source acceptance requires the same parsed script to work in every
allowed caller mode. The VM threads the full state. Observed hides only
the final caller store, keeping the exact returned heap and the execution
and observations which produced it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalVisibilityComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open Objects.Compound
open EvalCells (Store Scope Heap localId localFrame evalId top root context inside nested enter
  outer destination owner sameHeap)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open EvalCellsComposition (reserve reserve_eq declare declare_eq publish publish_eq
  readValue readValue_eq absent absent_eq gate gate_eq instantiate instantiate_eq writeVar
  writeVar_eq compareValue compareValue_eq claim claim_eq)
open EvalVisibility (Scenario Body Test)
variable {s t u z : Store} {caller strict direct : Bool} {x : String} {v : V}
  {h : Heap} {chain : Scope} {r : Env.Record} {p : Scenario} {b : Body} {test : Test}
open Flow.Linear.Query (Reads Observes)
variable {n : Nat}


open EvalVisibility (complete Witness lex read check)
open FunctionAccess (Mode)
variable {m : Mode} {src : String}

def run (caller : Bool) (p : Scenario) : Code Store Heap :=
  (start p).bind fun _ =>
    (emit p.test p.call.direct (p.strict caller) p.body).bind fun _ => observe p caller

theorem stages :
    Trace (run caller p) {} h z ↔ ∃ s u,
      Trace (start p) {} () s ∧
      Trace (emit p.test p.call.direct (p.strict caller) p.body) s (complete p.body) u ∧
      Trace (observe p caller) u h z := by
  rw [run,then_iff]
  constructor
  · rintro ⟨s,setup,rest⟩
    obtain ⟨c,u,ran,last⟩ := bind_iff.mp rest
    cases (emit_iff.mp ran).1
    exact ⟨_,_,setup,ran,last⟩
  · rintro ⟨s,u,setup,ran,last⟩
    exact ⟨_,setup,bind_iff.mpr ⟨_,_,ran,last⟩⟩

theorem run_iff :
    (∃ z, Trace (run caller p) {} h z) ↔ ∃ s t u v, Witness p caller s t u v h := by
  constructor
  · rintro ⟨z,hit⟩
    obtain ⟨s,u,setup,ran,last⟩ := stages.mp hit
    obtain ⟨_,t,v,executed⟩ := emit_iff.mp ran
    exact ⟨s,t,u,v,(start_eq p).symm.trans (store_trace.mp setup),executed,
      observe_iff.mp ⟨_,last⟩⟩
  · rintro ⟨s,t,u,v,w⟩
    obtain ⟨z,last⟩ := observe_iff.mpr w.observed
    exact ⟨z,stages.mpr ⟨s,u,store_trace.mpr ((start_eq p).trans w.before),
      emit_iff.mpr ⟨rfl,_,_,w.executed⟩,last⟩⟩

theorem no_leak (hit : Trace (run caller p) {} h z) (selected : p.test = .noLeak) :
    ∃ s u, Trace (absent top p.body.name) s true s ∧
      Trace (emit p.test p.call.direct (p.strict caller) p.body) s (complete p.body) u ∧
      Trace (absent top p.body.name) u true u := by
  obtain ⟨s,u,setup,ran,last⟩ := stages.mp hit
  obtain ⟨_,t,v,executed⟩ := emit_iff.mp ran
  have w : Witness p caller s t u v h := ⟨(start_eq p).symm.trans (store_trace.mp setup),
    executed,observe_iff.mp ⟨_,last⟩⟩
  obtain ⟨before,after⟩ := EvalVisibility.Witness.no_leak w selected
  refine ⟨s,u,trace_iff.mpr ?_,ran,trace_iff.mpr ?_⟩
  · rw [absent_eq,EvalCells.absent_iff.mpr before]
  · rw [absent_eq,EvalCells.absent_iff.mpr after]

def Observed (caller : Bool) (p : Scenario) := ∃ h z, Trace (run caller p) {} h z

theorem observed_iff (caller : Bool) (p : Scenario) :
    Observed caller p ↔ EvalVisibility.Observed caller p :=
  exists_congr fun _ => run_iff

theorem check_iff (p : EvalVisibility.Program) :
    check p = true ↔ ∀ caller, p.mode.includes caller = true → Observed caller p.test := by
  rw [EvalVisibility.check_iff]
  exact forall_congr' fun caller => imp_congr_right fun _ => (observed_iff caller p.test).symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass_iff : Pass m strict src ↔ EvalVisibility.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun caller => imp_congr_right fun _ => observed_iff caller _

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := EvalVisibility.read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true :=
  EvalVisibility.replay (pass_iff.mp ok)


theorem effects (ok : Pass m caller src) :
    ∃ ts p s t u v h z, LexedWith lex caller src ts ∧
      EvalVisibility.Read.script ts = some (p,[]) ∧ EvalVisibility.Read.admitted m p = true ∧
      EvalVisibility.Recovered p.call.text p.body ∧ Witness p caller s t u v h ∧
      Trace (run caller p) {} h z ∧
      Trace (EvalTransfer.perform (EvalVisibility.engine p.test) (emit p.test) true
        ⟨caller,p.call.direct⟩ (.primitive (.text p.call.text))) s (EvalResult.transfer (complete p.body)) u ∧
      Trace (observe p caller) u h z := by
  obtain ⟨ts,p,s,t,u,v,h,lexed,parsed,allowed,arg,w,eval⟩ :=
    EvalVisibility.Pass.effects (pass_iff.mp ok)
  obtain ⟨z,last⟩ := observe_iff.mpr w.observed
  exact ⟨ts,p,s,t,u,v,h,z,lexed,parsed,allowed,arg,w,
    stages.mpr ⟨s,u,store_trace.mpr ((start_eq p).trans w.before),
      emit_iff.mpr ⟨rfl,t,v,w.executed⟩,last⟩,
    (EvalTransfer.perform_iff (modeled p.test)).mpr eval,last⟩

end JsProof.Test262.EvalVisibilityComposition
