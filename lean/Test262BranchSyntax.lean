import Test262BranchSyntaxInit

/-!
A classic for initializer, one chosen call, a false first test and both post-loop observations. A bare in operator in the wrong conditional branch is never accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchSyntax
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

structure Program where
  condition : Bool
  first : Nat
  second : Nat
  deriving Lean.ToExpr

def loop (b : Bool) : Option (Outcome State V) := do
  let (.normal _,t) ← eval read (initializer b) initial | none
  guard (truthy (flag false) = false)
  pure (.normal .undef,t)

theorem stop (b : Bool) : loop b = some (.normal .undef,finalHeap b) := by
  rw [loop,(eval_iff ..).mpr (selected b)]
  rfl

def check (p : Program) :=
  match loop p.condition with
  | some (.normal (.primitive .undef),t) =>
    decide (ObjectBox.lookup t (counter true) = some (num p.first)) &&
    decide (ObjectBox.lookup t (counter false) = some (num p.second))
  | _ => false

structure Effects (_strict : Bool) (p : Program) : Prop where
  first : Runs read (initializer p.condition) initial
    (.normal (answer p.condition),finalHeap p.condition)
  update : Compound.Step initial (increment p.condition) (updated p.condition)
  hasProperty : p.condition = true →
    Objects.Search objectResult.2 (updated true).nodes.length (.string [])
      objectResult.2.nodes.length none
  stopped : loop p.condition = some (.normal .undef,finalHeap p.condition)
  lhs : ObjectBox.lookup (finalHeap p.condition) (counter true) = some (num p.first)
  rhs : ObjectBox.lookup (finalHeap p.condition) (counter false) = some (num p.second)

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  rw [check,stop]
  change (_ && _) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun ⟨l,r⟩ => ⟨selected _,assigned _,fun _ => lookup_empty,stop _,l,r⟩,
    fun ok => ⟨ok.lhs,ok.rhs⟩⟩

def lex := ValueChoice.lex

namespace Read

def count (b : Bool) :=
  take [.word "var",.word (counter b),.eq,.number 0,.semi]

def head (b : Bool) :=
  take [.word "var",.word (callee b),.eq,.word "function",.lp,.rp,.lc,
    .word (counter b),.addEq,.number 1,.semi]

def expected (b : Bool) : Reader Nat := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word (counter b),.comma] ts
  let (n,t) ← numberToken t
  pure (n,← take [.rp,.semi] t)

/-- Only the middle expression of the ternary has +In. The false test
and empty loop body are both checked explicitly. -/
def script : Reader Program := fun ts => do
  let t ← count false (← count true ts)
  let t ← AsyncFromSync.start "return" (← head true t)
  let t ← head false (← take [.lc,.rc,.semi,.rc,.semi] t)
  let (b,t) ← booleanToken (← take [.rc,.semi,.word "for",.lp] t)
  let t ← take [.word "?",.str [],.word "in",.word (callee true),.lp,.rp,.colon,
    .word (callee false),.lp,.rp,.semi,.word "false",.semi,.rp,.semi] t
  let (x,t) ← expected true t
  let (y,t) ← expected false t
  pure (⟨b,x,y⟩,t)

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

end JsProof.Test262.BranchSyntax
