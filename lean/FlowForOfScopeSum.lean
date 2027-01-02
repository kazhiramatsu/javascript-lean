import FlowForOfScopeFrames
import FlowLinearOptional

/-!
A checked operand is bound before adding to the running total and saving
its closure under index x − 1. The final lookup picks the latest write
at each index. Duplicate indices can leave another index absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}
open ForOf.Lexical (Table Totals)


open ForOf.Lexical (atIndex callAt sumStep totals sumCalls)

def find (i : Nat) : Table → Query.Op (Option Closure)
  | [] => .done none
  | (k,c)::rest => .read fun _ => if i = k then .done (some c) else find i rest

theorem find_eq (i : Nat) (t : Table) :
    Query.eval (find i t) = some (atIndex t i) := by
  induction t with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨k,c⟩ := entry
    rw [find,Query.eval,effect,atIndex]
    by_cases hit : i = k
    · rw [ite_eq_left hit,ite_eq_left hit];rfl
    · rw [ite_eq_right hit,ite_eq_right hit];exact ih

def call (h : Memory) (t : Table) (i : Nat) : Query.Op Answer :=
  (find i t).bind fun result => fetch result fun c => late h (LexicalMemory.invoke c)

theorem call_eq (h : Memory) (t : Table) (i : Nat) :
    Query.eval (call h t i) = callAt h t i := by
  rw [call,Query.bind,find_eq,callAt]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.lookup];exact continue_eq (late_invocation h)

def step (immutable : Bool) (x : Nat) : Code Totals Unit :=
  .read fun s =>
    if 0 < x ∧ x ≤ 3 ∧ s.sum+x ≤ 2^53 then
      (isolate s.memory (capture [] immutable (num x))).bind fun pair =>
        .write {s with memory := pair.2} (
          .read fun t => .write {t with sum := t.sum + x} (
            .read fun u => .write {u with functions := (x-1,pair.1)::u.functions} (.done ())))
    else .blocked "index or exactness bound"

theorem step_eq (immutable : Bool) (x : Nat) (s : Totals) :
    store (step immutable x) s = sumStep immutable s x := by
  rw [step,store_read,sumStep]
  by_cases bound : 0 < x ∧ x ≤ 3 ∧ s.sum+x ≤ 2^53
  · rw [ite_eq_left bound,ite_eq_left bound];rfl
  · rw [ite_eq_right bound,ite_eq_right bound];rfl

theorem exact_step {s t : Totals} {x : Nat} (ok : Trace (step imm x) s () t) :
    t.sum = s.sum + x ∧ 0 < x ∧ x ≤ 3 ∧
    (Values.Number.ofNat t.sum).finiteUnits = some (false,t.sum*2^1074) ∧
    Trace (call t.memory t.functions (x-1)) () (.normal (num x)) () := by
  rw [Trace,store_trace,step_eq] at ok
  rw [Trace,Query.trace,call_eq]
  exact ForOf.Lexical.sumStep_exact ok

def base : Totals := ⟨{outside := .tdz},0,[]⟩

def add (immutable : Bool) (a b c : Nat) :=
  Flow.Series.compile (step immutable) [a,b,c]

theorem add_eq (immutable : Bool) (a b c : Nat) :
    store (add immutable a b c) base = totals immutable a b c := by
  rw [add,Flow.Series.compile,Flow.Series.compile,Flow.Series.compile,Flow.Series.compile,totals]
  apply store_after (step_eq immutable a base)
  intro t
  apply store_after (step_eq immutable b t)
  intro u
  rw [store_then,step_eq]
  cases sumStep immutable u c <;> rfl

def counter (immutable : Bool) (a b c : Nat) : Query.Op (List Answer) :=
  (isolate base (add immutable a b c)).bind fun result =>
    let ask := call result.2.memory result.2.functions
    (ask 0).bind fun first => (ask 1).bind fun second => (ask 2).bind fun third =>
      .done [.normal (num result.2.sum),first,second,third]

theorem counter_eq (immutable : Bool) (a b c : Nat) :
    Query.eval (counter immutable a b c) = sumCalls immutable a b c := by
  rw [counter,Query.bind,Query.run,store_effect,add_eq,sumCalls]
  cases totals immutable a b c with
  | none => rfl
  | some sum =>
    dsimp only [Bind.bind,Option.bind,Option.map,ForOf.Lexical.readTotals]
    rw [Query.bind,call_eq]
    apply continue_eq
    intro x
    rw [Query.bind,call_eq]
    apply continue_eq
    intro y
    rw [Query.bind,call_eq]
    rfl

end JsProof.Test262.ForOfScopeComposition
