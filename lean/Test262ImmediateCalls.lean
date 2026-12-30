import Test262ImmediateCallsRun

/-!
A failed strict inequality guard keeps earlier writes and the current result. Later variables were declared but remain undefined. An unsupported comparison is kept separate from an executed guard failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ImmediateCalls
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open JsProof.Values (Number)
open TopLevel (varProperty)
open SimpleFormal (Head Created created initial host)

inductive End where
  | pass | first | second | third
  deriving DecidableEq, Repr

def outcome (q : Check) : Option Bool :=
  if q.actual ≤ 2^53 ∧ q.expected ≤ 2^53 then
    some ((Number.ofNat q.actual).strictEqual (.ofNat q.expected))
  else none

theorem outcome_iff {q} : outcome q = some true ↔ q.Passed := by
  rw [outcome,Check.Passed]
  split
  · rename_i h
    exact ⟨fun ok => ⟨h.1,h.2,Option.some.inj ok⟩,fun p => congrArg some p.2.2⟩
  · rename_i h
    exact ⟨fun ok => (nomatch ok),fun p => False.elim (h ⟨p.1,p.2.1⟩)⟩

/-- The failure world includes the return just assigned before the throw.
The thrown Test262Error itself is outside the observable heap projection. -/
def run (p : Program) : Option (End × Heap Unit) := do
  if !(← outcome p.named) then return (.first,left p.named)
  if !(← outcome p.anon) then return (.second,middle p.named p.anon)
  let after := right p.named p.anon p.wrapped
  if !(← outcome p.wrapped) then return (.third,after)
  pure (.pass,after)

theorem early {p} (fails : outcome p.named = some false) :
    let t := left p.named
    run p = some (.first,t) ∧
    Get deny t 4 x (.object 4) 1 (.normal (num p.named.actual),t) ∧
    Get deny t 4 y (.object 4) 1 (.normal .undef,t) ∧
    Get deny t 4 z (.object 4) 1 (.normal .undef,t) := by
  refine ⟨?_,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  rw [run,fails]
  rfl

theorem interrupted {p} (starts : p.named.Passed) (fails : outcome p.anon = some false) :
    let t := middle p.named p.anon
    run p = some (.second,t) ∧
    Get deny t 4 x (.object 4) 1 (.normal (num p.named.actual),t) ∧
    Get deny t 4 y (.object 4) 1 (.normal (num p.anon.actual),t) ∧
    Get deny t 4 z (.object 4) 1 (.normal .undef,t) := by
  refine ⟨?_,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  rw [run,outcome_iff.mpr starts,fails]
  rfl

theorem lastGuard {p} (starts : p.named.Passed) (next : p.anon.Passed)
    (fails : outcome p.wrapped = some false) :
    run p = some (.third,right p.named p.anon p.wrapped) := by
  rw [run,outcome_iff.mpr starts,outcome_iff.mpr next,fails]
  rfl

theorem Effects.completed {strict p} (ok : Effects strict p) :
    run p = some (.pass,right p.named p.anon p.wrapped) := by
  rw [run,outcome_iff.mpr ok.first.checked,outcome_iff.mpr ok.second.checked,
    outcome_iff.mpr ok.third.checked]
  rfl

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects strict p ∧
    run p = some (.pass,right p.named p.anon p.wrapped)

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have done : Effects strict p := approved_iff.mp ok
  exact ⟨_,_,lexedWith lex bind comment tokens strict,parsed,done,done.completed⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e,_⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.ImmediateCalls
