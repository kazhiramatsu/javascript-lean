import FlowAsyncEvalDefaultDriver
import Test262AsyncEvalDefault

/-!
Both profiles run a sloppy Script. The profile flag distinguishes an
async rejection from a synchronous throw, including the throw before an
async generator creates its iterator. Decoding failure is never a successful
syntax exception. All four formals facts and the queue come from the same
source, call and decoded declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncEvalDefaultComposition
open Flow.Linear
open AsyncEvalParams (Frame reserve assignSlot makeArguments)
open AsyncEvalDefault (Callable Declaration fillSlots place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {f : Callable} {d : Declaration}
open AsyncEvalDefault (Effect Client Exit early continueCall invoke client)
variable {old : Nat} {p : AsyncEvalDefault.Program} {c : Client}
open AsyncEvalDefault (State World driver ok syntaxObject failure jobs success)
variable {s t : World} {js : List AsyncEvalDefault.Job}
open AsyncEvalDefault (lexAll parse check inner valid)
variable {src : String} {promise : Bool}


def Verified (promise : Bool) (p : AsyncEvalDefault.Program) :=
  p.fn.promise = promise ∧ valid p.fn = true ∧
    ∃ d, inner p.fn.text = some d ∧ ∃ s js t, Execution p d s js t

theorem verified_iff : Verified promise p ↔ AsyncEvalDefault.Verified promise p := by
  constructor
  · rintro ⟨mode,legal,d,decoded,s,js,t,run⟩
    exact ⟨mode,legal,d,decoded,s,js,t,execution_iff.mp run⟩
  · rintro ⟨mode,legal,d,decoded,s,js,t,run⟩
    exact ⟨mode,legal,d,decoded,s,js,t,execution_iff.mpr run⟩

theorem check_iff : check promise p = true ↔ Verified promise p :=
  AsyncEvalDefault.check_iff.trans verified_iff.symm

def Pass (promise : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll false src ts ∧ parse promise ts = some p ∧ Verified promise p

theorem pass_iff : Pass promise src ↔ AsyncEvalDefault.Pass promise src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl verified_iff)

theorem pass {src header body : String} {ts : AsyncEvalDefault.Tokens}
    {p : AsyncEvalDefault.Program} {promise}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse promise ts = some p)
    (ok : check promise p = true) : Pass promise (script false src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens false,read,check_iff.mp ok⟩

theorem replay (h : Pass promise src) :
    ∃ ts p, LexedWith lexAll false src ts ∧ parse promise ts = some p ∧
      check promise p = true := (pass_iff.mp h).replay

theorem effects (h : Pass promise src) :
    ∃ ts p d s js t, LexedWith lexAll false src ts ∧ parse promise ts = some p ∧
      inner p.fn.text = some d ∧ AsyncEvalDefault.Parsed p.fn.text d ∧
      p.fn.promise = promise ∧ p.fn.names.Nodup ∧
      AsyncEvalParams.lookup p.fn.current p.fn.frame = some .uninitialized ∧
      d.name ∈ p.fn.names ∧
      Trace ((prepare p.fn).bind fun _ => gate d.name) [] .syntaxError p.fn.frame ∧
      (∀ old rhs, Trace (call p.fn ⟨d.name,rhs⟩) (seed old) () (early p.fn old)) ∧
      p.expected = .syntax ∧ p.count = 0 ∧
      Execution p d s js t ∧ js.map Prod.fst = (success promise).path ∧
      t.data = success promise ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ n, (driver (client p d)).run n = some t ↔ jobs promise ≤ n := by
  obtain ⟨ts,p,lex,read,verified⟩ := h
  have prior := verified_iff.mp verified
  obtain ⟨d,parse,s,js,t,run⟩ := verified.2.2
  obtain ⟨d',parse',parsed,bound,_,hit,skip,error,count⟩ := prior.blocked
  rw [parse] at parse'
  cases parse'
  refine ⟨ts,p,d,s,js,t,lex,read,parse,parsed,prior.mode,prior.unique,
    prior.default_uninitialized,bound,interval.mpr ⟨hit,rfl⟩,
    fun old rhs => call_iff.mpr (skip old rhs),error,count,run,?_⟩
  rw [← prior.mode]
  exact (observed run).2

end JsProof.Test262.AsyncEvalDefaultComposition
