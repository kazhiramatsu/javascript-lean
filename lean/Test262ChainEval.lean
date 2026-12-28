import Test262ChainEvalProgram

/-!
The outer reader requires optional application at both sites. Inner source text is fully tokenized and checked by the typed eval engine, independently of the assertion arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainEval
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open EvalScopes (State Store Memory evaluator setCell lookupValue load Loaded)

def lex := Optional.lex

namespace Read
open ChainFlow.Read (head beginConst)

def initializer : Reader Text := fun ts => do
  let (s,t) ← textToken (← beginConst "a" ts)
  pure (s,← take [.semi] t)

def indirect : Reader Text := fun ts => do
  let (s,t) ← textToken (← take [.word "eval",Optional.link,.lp] ts)
  pure (s,← take [.rp] t)

def expected : Reader (Text × Text) := fun ts => do
  let (e,t) ← textToken (← take [.comma] ts)
  let (msg,t) ← textToken (← take [.comma] t)
  pure ((e,msg),← take [.rp,.semi] t)

def script : Reader Program := fun ts => do
  let (outer,t) ← initializer ts
  let (a,t) ← initializer (← take [.word "function",.word "fn",.lp,.rp,.lc] t)
  let (q,t) ← indirect (← AsyncFromSync.start "return" t)
  let t ← head (← take [.semi,.rc] t)
  let ((x,m),t) ← expected (← take [.word "fn",.lp,.rp] t)
  let t ← AsyncFromSync.tight (← take [.lp,.word "a"] (← beginConst "b" t))
  let (r,t) ← indirect (← take [.arrow] t)
  let (arg,t) ← textToken (← take [.rp,.lp] t)
  let t ← head (← take [.rp,.semi] t)
  let ((y,n),t) ← expected (← take [.word "b"] t)
  pure (⟨outer,a,q,x,m,r,arg,y,n⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl


def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.ChainEval
