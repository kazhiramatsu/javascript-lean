import Test262CallTailRead

/-!
Script certificate covering setup, the original TCO helper count, execution and the final harness assertion. The six syntactic forms have separate strict and sloppy admission. The only dynamic evaluation creates the local binding before the first recursive activation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTail
open Values (Number Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects (Object Descriptor ObjectId)
open Objects.Compound
open EvalCells (Memory Heap)
open WithEval (environment globalScope)
open JsProof.Test262.Runtime (Tokens)
open TemplateTail (Stack Label Within perform minusOne test_zero predecessor limit)

open TemplateTail (helper count Helper helper_iff)
open EvalCells (context)

def installAlias (h : Heap) (chain : List Env.Record) (owner : Env.Record) :
    Option Heap := do
  let (_,t) ← WithEval.assign (context "eval") chain owner
    (WithEval.fetch (context "f") chain owner) h
  pure t

def setup (p : Program) : Option Heap := do
  let h := initial p
  match p with
  | .factory | .self => pure h
  | .globalAlias => installAlias h [globalScope] globalScope
  | .localAlias => installAlias h [.frame 0,globalScope] (.frame 0)
  | .dynamic =>
    let (v,s) ← WithEval.fetch (context "eval") [.frame 0,globalScope] globalScope h
    guard (directEval p v = true)
    let t := {s with extra := EvalCells.install ⟨0,"eval"⟩ none s.extra}
    installAlias t [.frame 1,.frame 0,globalScope] (.frame 0)
  | .viaWith =>
    let (.object scope,s) ← WithEval.fetch (context "scope") [globalScope] globalScope h | none
    let (_,t) ← WithEval.assign (context "f") [.object scope true,globalScope] globalScope
      (fun w => some (fn,w)) s
    let (.object i,u) ← WithEval.fetch (context "scope") [globalScope] globalScope t | none
    let (v,w) ← WithEval.fetch (context "f") [globalScope] globalScope u
    let (.normal (),y) ← Env.putBinding (context "eval") w i v | none
    pure y

theorem prepared (p : Program) : setup p = some (publish p) := by cases p <;> rfl

def succeeds (strict : Bool) (p : Program) := decide (p.strictScript = strict)

def Pass (strict : Bool) (aux src : String) :=
  Helper aux ∧ ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
    p.strictScript = strict ∧ setup p = some (publish p) ∧ ∀ ks, Execution p count ks

theorem pass {raw header body aux : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (mode : succeeds strict p = true)
    (harness : helper aux = some count) : Pass strict aux (script strict raw) :=
  ⟨helper_iff.mp harness,ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,
    of_decide_eq_true mode,prepared p,fun ks => arbitrary p ks (by decide)⟩

theorem replay {src aux strict} (ok : Pass strict aux src) :
    helper aux = some count ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      succeeds strict p = true := by
  obtain ⟨read,ts,p,seen,parsed,mode,_⟩ := ok
  exact ⟨helper_iff.mpr read,ts,p,seen,parse_iff.mpr parsed,decide_eq_true mode⟩

theorem Pass.result (ok : Pass strict aux src) (ks : Stack) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
    setup p = some (publish p) ∧
    execute p count ks (count+1) = some (.undef,ks) ∧
    execute p count ks count = none ∧
    (∀ m z, Trace p (callers p ks) (begin p ks count) m z →
      count = m ∧ finalState p ks = z) := by
  obtain ⟨_,ts,p,seen,parsed,_,ready,run⟩ := ok
  have yes := (run ks).budget (count+1)
  have no := (run ks).budget count
  rw [ite_eq_left (Nat.lt_succ_self _)] at yes
  rw [ite_eq_right (Nat.lt_irrefl _)] at no
  exact ⟨ts,p,seen,parse_iff.mpr parsed,ready,yes,no,fun _ _ other => (run ks).trace.unique other⟩

theorem Pass.fixed (ok : Pass strict aux src) (origin : helper aux = some n) : n = count :=
  Option.some.inj (origin.symm.trans (helper_iff.mpr ok.1))

end JsProof.Test262.CallTail
