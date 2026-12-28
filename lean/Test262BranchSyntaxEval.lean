import Test262BranchSyntaxEvalText

/-!
The source has at least one direct eval call. Each actual UTF-16 argument is decoded with complete input consumption, and the same conditional evaluation holds for every incoming heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchSyntaxEval
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put Brand)
open ValueChoice (eval Runs eval_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken booleanToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

structure Probe where
  sourceText : Text
  expected : Bool
  diagnostic : Text
  deriving Lean.ToExpr

structure Program where
  first : Probe
  rest : List Probe
  deriving Lean.ToExpr

def Program.all (p : Program) := p.first :: p.rest

def accepted (p : Probe) :=
  match decode p.sourceText with
  | none => false
  | some b => decide (b.reply = p.expected)

structure Verified (caller : Bool) (p : Probe) : Prop where
  source : ∃ b, decode p.sourceText = some b ∧ b.reply = p.expected
  execution : ∀ h, EvalResult.Performs engine true ⟨caller,true⟩
    (.primitive (.text p.sourceText)) h (.normal (flag p.expected)) h

theorem accepted_iff (caller : Bool) (p : Probe) :
    accepted p = true ↔ Verified caller p := by
  constructor
  · intro ok
    rw [accepted] at ok
    cases parsed : decode p.sourceText with
    | none => rw [parsed] at ok; cases ok
    | some b =>
      rw [parsed] at ok
      have same : b.reply = p.expected := of_decide_eq_true ok
      refine ⟨⟨b,parsed,same⟩,?_⟩
      intro h
      rw [← same]
      exact complete parsed caller h
  · intro ok
    obtain ⟨b,parsed,same⟩ := ok.source
    rw [accepted,parsed]
    exact decide_eq_true same

def check (p : Program) := p.all.all accepted

def Effects (caller : Bool) (p : Program) :=
  ∀ q ∈ p.all, Verified caller q

theorem check_iff (caller : Bool) (p : Program) :
    check p = true ↔ Effects caller p := by
  rw [check,Values.checked_all]
  exact ⟨fun ok q mem => (accepted_iff caller q).mp (ok q mem),
    fun ok q mem => (accepted_iff caller q).mpr (ok q mem)⟩

theorem Effects.first {caller p} (ok : Effects caller p) (h : World) :
    EvalResult.perform engine true ⟨caller,true⟩ (.primitive (.text p.first.sourceText)) h =
      some (.normal (flag p.first.expected),h) :=
  EvalResult.perform_iff.mpr ((ok p.first (.head _)).execution h)

def lex := ValueChoice.lex

namespace Read

def probe : Reader Probe := fun t => do
  let (sourceText,t) ← textToken (← take [.word "if",.lp,.lp,.word "eval",.lp] t)
  let (target,t) ← booleanToken (← take [.rp,.rp,.word "!=="] t)
  let (msg,t) ← BranchValue.Read.failure (← take [.rp,.lc] t)
  pure (⟨sourceText,target,msg⟩,← take [.rp,.semi,.rc] t)

def more : Nat → Reader (List Probe)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (q,t) ← probe t
    let (qs,t) ← more n t
    pure (q::qs,t)

def script : Reader Program := fun t => do
  let (q,t) ← probe t
  let (qs,t) ← more 16 t
  pure (⟨q,qs⟩,t)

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

end JsProof.Test262.BranchSyntaxEval
