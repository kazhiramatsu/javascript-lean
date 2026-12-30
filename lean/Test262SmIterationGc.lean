import Test262SmIterationGcBusy

/-!
Only the sloppy Script goal has mapped parameters and permits the with statement. All 29 cases and every trial in the three explicit control groups are consumed. A successful profile requires nine host collections and completion of each history, including the final post-completion requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

def rows : Nat → Tokens → Option (List Row × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (r,t) ← row ts
    let (rs,t) ← rows n t
    pure (r::rs,t)

structure Program where
  cases : List Row
  handlers : List History
  cleanups : List History
  nested : List History
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (runs,t) ← rows 29 (← helper (← prelude ts))
  let (a,t) ← group .handler t
  let (b,t) ← group .cleanup t
  let (c,t) ← group .nested t
  recursion t
  pure ⟨runs,a,b,c⟩

def batch : List Row → Option Nat
  | [] => some 0
  | r::rs => do
    let a ← execute r
    let b ← batch rs
    pure (a+b)

inductive Completed : List Row → Nat → Prop where
  | nil : Completed [] 0
  | cons : Evaluated r a → Completed rs b → Completed (r::rs) (a+b)

theorem batch_iff : batch rs = some n ↔ Completed rs n := by
  constructor
  · intro ok
    induction rs generalizing n with
    | nil => cases ok;exact .nil
    | cons r rs ih =>
      rw [batch] at ok
      obtain ⟨_,seen,rest⟩ := unpack ok
      obtain ⟨_,all,out⟩ := unpack rest
      cases out
      exact .cons (evaluated_iff.mp seen) (ih all)
  · intro all
    induction all with
    | nil => rfl
    | cons seen _ ih => exact repack (evaluated_iff.mpr seen) (repack ih rfl)

theorem Completed.each (all : Completed rs n) (seen : r ∈ rs) :
    ∃ cost, Evaluated r cost := by
  induction all with
  | nil => cases seen
  | cons step _ ih =>
    cases seen with
    | head => exact ⟨_,step⟩
    | tail _ mem => exact ih mem

theorem Completed.append (a : Completed xs n) (b : Completed ys m) :
    Completed (xs ++ ys) (n+m) := by
  induction a with
  | nil => rw [List.nil_append,Nat.zero_add];exact b
  | cons step _ ih => rw [List.cons_append,Nat.add_assoc];exact .cons step ih

def approved (p : Program) :=
  decide (batch p.cases = some 9) &&
  decide (repeatRuns Variant.handler.body p.handlers = some 0) &&
  decide (repeatRuns Variant.cleanup.body p.cleanups = some 0) &&
  decide (repeatRuns Variant.nested.body p.nested = some 0)

structure Runs (p : Program) : Prop where
  first : Both (sequence [num 1] halt) firstChecks 0
  samples : Completed p.cases 9
  handlers : Series Variant.handler.body p.handlers 0
  cleanups : Series Variant.cleanup.body p.cleanups 0
  nested : Series Variant.nested.body p.nested 0
  refused : Reentered

theorem approved_iff : approved p = true ↔ Runs p := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq,batch_iff,series_iff]
  exact ⟨fun ⟨⟨⟨x,y⟩,z⟩,w⟩ => ⟨first_script,x,y,z,w,reentered⟩,
    fun ok => ⟨⟨⟨ok.samples,ok.handlers⟩,ok.cleanups⟩,ok.nested⟩⟩

def Pass (strict : Bool) (source : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨mode,ts,p,spelling,read,checked⟩ := ok
  exact ⟨mode,ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmIterationGc
