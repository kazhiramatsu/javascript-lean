import FlowLexicalCaptureCheck
import FlowAnnexIterationPull
import Test262LexicalCapture

/-!
Both strict modes use the same capture law for every initial memory.
The projected function objects are checked by ordinary property access
in a separate heap. No getter is invoked on a successful data read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Lexical (Memory Local Atom Answer globals)
open LexicalCapture (Report before capture alter)
variable {h t u : Memory} {source : LexicalCapture.Input} {v : Atom} {r : Report}
open LexicalCapture (matchesEnd innerName check heap noCall)
open GeneratorMeta (key)
open LexicalShadow (accepted)
variable {p : LexicalCapture.Program}


open LexicalCapture (lex parse check)
variable {strict : Bool} {src : String}


def Fetches (p : LexicalCapture.Program) (name : String) (value : Atom) :=
  Trace (AnnexIteration.read noCall 0 (key name) (.object 0) 1)
    (heap p.input) (.normal value) (heap p.input)

structure Observed (p : LexicalCapture.Program) : Prop where
  calls : ∀ h, ∃ t, Trace (execute p) h () t
  result : LexicalCapture.Correct p
  functionGet : Fetches p (innerName p.input.kind) (.object 4)
  beforeGet : p.input.kind ≠ .late → Fetches p "probeBefore" (.object 3)
  globalGet : p.input.kind = .shared → Fetches p "x" p.input.inner
  later : ∀ h more v, ∃ r t post, Trace (run p.input) h r t ∧
    Trace (alterLater more v) t () post ∧
    Trace (LexicalMemory.invoke before) post (.normal v) post ∧
    Trace (LexicalMemory.invoke r.inner) post
      (.normal (if p.input.kind = .shared then v else p.input.inner)) post

theorem observed_iff : Observed p ↔ LexicalCapture.Observed p := by
  constructor
  · intro observed
    refine ⟨fun h => ?_,observed.result,AnnexIteration.read_iff.mp observed.functionGet,
      fun e => AnnexIteration.read_iff.mp (observed.beforeGet e),
      fun e => AnnexIteration.read_iff.mp (observed.globalGet e),?_⟩
    · obtain ⟨t,hit⟩ := observed.calls h
      exact (execute_iff.mp hit).1
    · intro h more v
      obtain ⟨r,t,post,first,next,x,y⟩ := observed.later h more v
      obtain ⟨rfl,rfl⟩ := run_iff.mp first
      have found : alter (LexicalCapture.run p.input h).final more v = post := Option.some.inj (store_trace.mp next)
      cases found
      exact ⟨(LexicalMemory.invoke_iff.mp x).1,(LexicalMemory.invoke_iff.mp y).1⟩
  · intro observed
    refine ⟨fun h => ⟨_,execute_iff.mpr ⟨observed.calls h,rfl⟩⟩,observed.result,
      AnnexIteration.read_iff.mpr observed.functionGet,
      fun e => AnnexIteration.read_iff.mpr (observed.beforeGet e),
      fun e => AnnexIteration.read_iff.mpr (observed.globalGet e),?_⟩
    intro h more v
    have eq := observed.later h more v
    exact ⟨_,_,alter (LexicalCapture.run p.input h).final more v,
      run_iff.mpr ⟨rfl,rfl⟩,trace_iff.mpr rfl,LexicalMemory.invoke_iff.mpr ⟨eq.1,rfl⟩,
      LexicalMemory.invoke_iff.mpr ⟨eq.2,rfl⟩⟩

theorem check_iff : check p = true ↔ Observed p := LexicalCapture.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalCapture.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalCapture.replay (pass_iff.mp h)

end JsProof.Test262.LexicalCaptureComposition
