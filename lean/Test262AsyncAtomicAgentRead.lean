import Test262AsyncAtomicAgentRun

/-!
Read the authenticated Script including both async then callbacks, ASI-sensitive arrow boundaries and the expanded worker Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

open AsyncFromSync (take tight textToken)
open AtomicAgent (Context host setup expand afterStart reportValue notice child)

def lex := AtomicAgent.lex

def parent (v : View) (ts : Tokens) : Option Tokens := do
  let ts ← host "safeBroadcastAsync" ts
  let ts ← take [.word v.name,.comma,.word "RUNNING",.comma,v.literal 1,.rp] ts
  let ts ← take [.dot,.word "then",.lp,.word "async"] ts
  let ts ← tight ts
  let ts ← take [.word "agentCount"] ts <|> take [.lp,.word "agentCount",.rp] ts
  let ts ← take [.arrow,.lc] (← tight ts)
  let ts ← take [.word "agentCount",.comma,v.literal 1,.comma] (← AtomicImmediate.same ts)
  let (_,ts) ← textToken ts
  take [.rp,.semi] ts

def assertion (env : Context) : Read Text := fun t => do
  let t ← take [.word "await"] (← AtomicImmediate.same t)
  let t ← host "getReportAsync" t
  let (wanted,t) ← reportValue env (← take [.rp,.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (wanted,← take [.rp,.semi] t)

def continuation (env : Context) (v : View) (body : Body) : Read Program := fun ts => do
  let t ← parent v ts
  let (x,t) ← assertion env t
  let (y,t) ← assertion env t
  let (some post,t) ← notice v t | none
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,body,x,y,post⟩,t)

theorem linked (ok : continuation env v body ts = some (p,last)) :
    p.view = v ∧ p.code = body := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨post,_⟩,_,ok⟩ := unpack ok
  cases post with
  | none => cases ok
  | some =>
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,rfl⟩

def header : Read (Context × Option View) := fun ts => do
  let (true,ts) ← AtomicWaitGate.announce ts | none
  setup ts

def readProgram : Read Program := fun ts => do
  let ((env,prior),ts) ← header ts
  let (text,ts) ← expand env (ts.length+1) true ts
  let (view,ts) ← afterStart prior ts
  let body ← child true view text
  continuation env view body ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ env prior beginAt endAt rest ts, header tokens = some ((env,prior),beginAt) ∧
    AtomicAgent.Expanded env true beginAt text endAt ∧ afterStart prior endAt = some (p.view,rest) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    AtomicAgent.receive true p.view ts = some (p.code,[]) ∧
    continuation env p.view p.code rest = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨⟨⟨env,prior⟩,a⟩,outer,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨view,c⟩,next,more⟩ := unpack more
  obtain ⟨body,inner,done⟩ := unpack more
  obtain ⟨rfl,rfl⟩ := linked done
  obtain ⟨safe,ts,scan,childBody⟩ := AtomicAgent.child_read inner
  exact ⟨text,env,prior,a,b,c,ts,outer,AtomicAgent.expanded build,next,safe,scan,childBody,done⟩

end JsProof.Test262.AsyncAtomicAgent
