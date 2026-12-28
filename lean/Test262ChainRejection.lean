import Test262ChainRejectionRead
import Test262ChainRejectionClient

/-! The host checkpoint is separate from the five assertions. A well-formed finding cannot be replayed as a conformance pass. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

/-- At the empty-queue checkpoint there is exactly one tracked identity.
This statement contains no call to the executable driver. -/
def Witness (p : Program) : Prop :=
  ∃ jobs d m, PromiseSpec.Evaluate (Specification p) jobs d m ∧
    jobs.map Prod.fst = [.a,.d,.x,.y,.e,.done] ∧ (Specification p).accept d ∧
    m.queue = [] ∧ (∀ i, m.tracked i ↔ i = 6) ∧
    m.slot 6 = some (.settled (.rejected Async.undef))

theorem interpret {p} (found : Finding p) : Witness p := by
  obtain ⟨s,jobs,t,first,run,order,_,actual,done,ids,one,why,_,_⟩ := found
  obtain ⟨m,ev,rep⟩ := PromiseSpec.start_sound (implements p) first run
  have ord := history run
  rw [from_start first,List.nil_append,order] at ord
  refine ⟨jobs,t.data,m,ev,order,⟨actual,ord,done,ids⟩,ev.final.2,?_,(rep.cells 6).symm.trans why⟩
  intro i
  rw [← rep.tracker,one,List.mem_singleton]

theorem Witness.excludes_conformance {p} (bad : Witness p) :
    ¬ ∃ jobs, PromiseSpec.Conforms (Specification p) jobs := by
  obtain ⟨_,_,_,ev,_,_,_,one,_⟩ := bad
  rintro ⟨_,_,_,other,_,clean⟩
  obtain ⟨_,_,_,_,_,same⟩ := PromiseSpec.deterministic (implements p) ev other
  exact clean 6 ((same 6).mp ((one 6).mpr rfl))

def Diagnostic (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧ Finding p ∧ Witness p

theorem diagnostic {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,sound ok,interpret (sound ok)⟩

theorem no_clean_execution {caller src} (bad : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧
      ∀ fuel, (driver p).check fuel = false := by
  obtain ⟨ts,p,tokens,read,_,witness⟩ := bad
  have never := fun h => witness.excludes_conformance ((PromiseSpec.passes_iff (implements p)).mp h)
  refine ⟨ts,p,tokens,parse_iff.mpr read,?_⟩
  intro fuel
  cases e : (driver p).check fuel with
  | true => exact False.elim (never (AsyncEdge.Driver.checked e))
  | false => rfl

end JsProof.Test262.ChainRejection
