import FlowEvalCellsRun
import Test262EvalCells

/-!
Non-strict direct eval with mutable cells. The parser ties the inner code
to its actual string. Witness equivalence hides the final caller store,
while run_iff and effects retain both this store and the error heap.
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


open EvalCells (lex parse check)
variable {src : String}

theorem witness_iff : (∃ z, Trace (run p) {} h z) ↔ EvalCells.Witness p h := by
  constructor
  · rintro ⟨z,ran⟩
    obtain ⟨s,t,u,a,v,out,c,w⟩ := run_iff.mp ran
    exact ⟨_,_,_,_,_,_,_,_,w⟩
  · rintro ⟨s,t,u,a,v,out,c,z,w⟩
    exact ⟨z,run_iff.mpr ⟨_,_,_,_,_,_,_,w⟩⟩

theorem check_iff : check p = true ↔ ∃ h z, Trace (run p) {} h z := by
  rw [EvalCells.check_iff]
  exact exists_congr fun _ => witness_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
    ∃ h z, Trace (run p) {} h z

theorem pass_iff : Pass strict src ↔ EvalCells.Pass strict src :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (exists_congr fun _ => witness_iff)))

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (Test262.script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  EvalCells.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬Pass true src := fun h => nomatch h.1

theorem effects (ok : Pass strict src) :
    ∃ ts p s t u a v out c z h, LexedWith lex strict src ts ∧
      EvalCells.Read.script ts = some (p,[]) ∧ EvalCells.inner p.source = some p.body ∧
      Trace (run p) {} h z ∧ EvalCells.Evidence p s t u a v out c z h ∧
      Trace (EvalTransfer.perform EvalCells.engine emit true ⟨strict,true⟩
        (.primitive (.text p.source))) ⟨s,none⟩ (.normal v) out := by
  obtain ⟨ts,p,s,t,u,a,v,out,c,z,h,lexed,parsed,arg,w,eval⟩ :=
    EvalCells.Pass.effects (pass_iff.mp ok)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,lexed,parsed,arg,run_iff.mpr ⟨_,_,_,_,_,_,_,w⟩,w,
    (EvalTransfer.perform_iff modeled).mpr eval⟩

theorem escaped {z : Store} (ran : Trace (run p) {} h z)
    (del : p.body.change = .deletion) :
    ∃ s out, ∃ c : Closure, Trace (emit true false p.body) ⟨s,none⟩ (.normal (.object c.id)) out ∧
      out.escaped = some c ∧ c.chain = active ∧ c.name = p.body.name ∧
      z = out.store ∧ EvalCells.fetch ⟨localId,p.body.name⟩ z.memory = none ∧
      Trace (invoke c) z h z := by
  obtain ⟨s,t,u,a,v,out,c,w⟩ := run_iff.mp ran
  obtain ⟨rfl,chain,name,same,empty,_⟩ := w.escaped del
  obtain ⟨saved,held,_,_,_,_⟩ := w.steps.deletion del
  have chosen := w.chosen
  rw [EvalCells.callback,del,held] at chosen
  obtain ⟨_,_,chosen⟩ := GeneratorMeta.unpack chosen
  cases chosen
  exact ⟨_,_,_,emit_iff.mpr ⟨_,_,_,_,rfl,w.steps⟩,held,chain,name,same,empty,
    invoke_iff.mpr ⟨w.callable,w.raised,rfl⟩⟩

end JsProof.Test262.EvalCellsComposition
