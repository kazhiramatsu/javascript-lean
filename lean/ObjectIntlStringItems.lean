import ObjectIntlStringList

/-!
The argument is omitted, undefined or a heap object. Acquiring a
sync iterator precedes reading the first result. The execution proofs
record the exact iterator operation that failed. A completed proof
is stable under any increase to its search budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList
open Iteration (Record operations)
open Assignment.Closing (Hooks)

variable {S : Type}

def run (ops : Hooks S) (sym : SymbolId) (fuel : Nat) (input : Value) (h : Heap S) :
    Option (Outcome S Items) :=
  match input with
  | .primitive .undef => some (.normal [],h)
  | .object i => match Spread.acquire (operations ops true i sym) h with
    | .failed _ none _ => none
    | .failed _ (some e) t => some (abrupt e,t)
    | .ready r t => scan ops r fuel [] t
  | _ => none

inductive Extracted (ops : Hooks S) (sym : SymbolId) (h : Heap S) : Value → Nat → Outcome S Items → Prop where
  | empty : Extracted ops sym h .undef 0 (.normal [],h)
  | failed (acquired : Spread.acquire (operations ops true i sym) h = .failed atOp (some e) t) :
      Extracted ops sym h (.object i) 0 (abrupt e,t)
  | ready (acquired : Spread.acquire (operations ops true i sym) h = .ready r t)
      (read : Scanned ops r [] t n out) : Extracted ops sym h (.object i) n out

variable {ops : Hooks S} {sym : SymbolId} {h : Heap S} {n fuel : Nat}
  {input : Value} {out : Outcome S Items}

theorem Extracted.run (p : Extracted ops sym h input n out) (enough : n ≤ fuel) :
    run ops sym fuel input h = some out := by
  cases p with
  | empty => rfl
  | failed got => rw [run,got]
  | ready got read => rw [run,got]; exact read.run enough

theorem run_iff : run ops sym fuel input h = some out ↔
    ∃ n, n ≤ fuel ∧ Extracted ops sym h input n out := by
  refine ⟨?_,fun ⟨_,enough,p⟩ => p.run enough⟩
  intro ok
  cases input with
  | primitive d =>
    cases d <;> cases ok
    exact ⟨_,Nat.zero_le _,.empty⟩
  | symbol _ => cases ok
  | object i =>
    rw [run] at ok
    split at ok
    · cases ok
    · next atOp err t got =>
        cases ok
        exact ⟨_,Nat.zero_le _,.failed got⟩
    · next recd t got =>
        obtain ⟨n,le,proof⟩ := scan_iff.mp ok
        exact ⟨n,le,.ready got proof⟩

theorem increase {more} (ok : run ops sym fuel input h = some out) (bound : fuel ≤ more) :
    run ops sym more input h = some out := by
  obtain ⟨n,le,p⟩ := run_iff.mp ok
  exact p.run (Nat.le_trans le bound)

theorem value_failure {r : Record} {t : Heap S} {e} {seen : Items}
    (failed : Iteration.Moved ops true r h (.failed .value e,t)) :
    scan ops r (fuel+1) seen h = some (abrupt e,t) :=
  (Scanned.failed failed).run (Nat.succ_le_succ (Nat.zero_le _))

theorem not_string {r : Record} {t : Heap S} {v} {seen : Items}
    (move : Iteration.Moved ops true r h (.item v,t)) (bad : asString v = none) :
    scan ops r (fuel+1) seen h = Assignment.Closing.close ops t r.iterator .typeError := by
  rw [scan,move.run]
  dsimp only [bind,Option.bind]
  rw [bad]

end JsProof.Objects.Intl.StringList
