import Test262EvalVisibilityObserve
import Test262Reflexivity

/-!
Same parsed test in each permitted caller mode. The final observation is tied to the complete inner and outer text and the exact effect of the underlying eval operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

theorem Witness.no_leak {p caller s t u v h} (ok : Witness p caller s t u v h)
    (selected : p.test = .noLeak) :
    Env.Resolves (context p.body.name) s.heap top (.normal none,s.heap) ∧
      Env.Resolves (context p.body.name) u.heap top (.normal none,u.heap) := by
  refine ⟨?_,EvalVisibility.no_leak selected ok.observed⟩
  have prior := ok.before
  rw [start,selected] at prior
  obtain ⟨_,a,endState⟩ := unpack prior
  cases endState
  exact EvalCells.absent_iff.mp (allowed a)

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,tokens,parsed,(check_iff p).mpr result⟩


theorem Pass.effects {m caller src} (ok : Pass m caller src) :
    ∃ ts p s t u v h, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Read.admitted m p = true ∧ Recovered p.call.text p.body ∧
      Witness p caller s t u v h ∧
      EvalResult.Performs (engine p.test) true ⟨caller,p.call.direct⟩
        (.primitive (.text p.call.text)) s (EvalResult.transfer (complete p.body)) u := by
  obtain ⟨mode,ts,p,lexed,parsed,verified⟩ := ok
  obtain ⟨h,s,t,u,v,w⟩ := verified caller mode
  obtain ⟨source,allowed,_⟩ := read_iff.mp parsed
  exact ⟨ts,p.test,s,t,u,v,h,lexed,source,allowed,recovered (argument parsed),w,
    .complete (directive := p.test.body.directive) (body := p.test.body)
      (c := complete p.test.body) rfl rfl (repack (argument parsed) rfl)
        (evaluate_iff.mpr ⟨rfl,t,v,w.executed⟩)⟩

end JsProof.Test262.EvalVisibility
