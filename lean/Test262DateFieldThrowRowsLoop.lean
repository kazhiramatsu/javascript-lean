import Test262DateFieldThrowSelection

/-! The callback is invoked synchronously, so the selected row retains
its current index. The constructor loop omits the diagnostic index
argument. Every success takes the catch path on the user exception. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)

def diagnosticIndex : Site → Nat → V
  | .create,_ => .undef
  | .utc,n => scalar n

def agrees (p : Program) :=
  Values.Number.sameValue (.ofInt p.numericThrow) (.ofInt p.expected) = true

structure Caught (p : Program) (ts : List Term) (log : Log) (arg : V) (i : Nat) : Prop where
  realm : Installed (initial ts log).heap
  index : arg = diagnosticIndex p.site i
  conversion : Parameter.Raised (ops p) 0 (initial ts log) p.site (inputs ts)
    (scalar p.numericThrow) (post p ts log)
  called : execute p ts log = some (.throwValue (scalar p.numericThrow),post p ts log)
  effect : (post p ts log).extra = hit p :: log
  compare : agrees p

inductive Traversed (p : Program) :
    List (List Term) → Nat → Log → Nat → Log → Prop where
  | done : Traversed p [] i log i log
  | step : Caught p ts log diag i → Traversed p rows (i+1) (hit p :: log) j tail →
      Traversed p (ts :: rows) i log j tail

theorem traversed {p : Program} (eq : agrees p) {groups : List (List Term)}
    (ok : groups.all admissible = true) (i : Nat) (log : Log) :
    ∃ tail, Traversed p groups i log (i + groups.length) tail ∧
      tail.length = log.length + groups.length := by
  induction groups generalizing i log with
  | nil => exact ⟨log,.done,rfl⟩
  | cons ts rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨tail,trace,length⟩ := ih ok.2 (i+1) (hit p :: log)
    refine ⟨tail,?_,?_⟩
    · rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact .step (diag:=diagnosticIndex p.site i)
        ⟨installed ts log,rfl,prior p log ok.1,executed p log ok.1,rfl,eq⟩ trace
    · rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact length

end JsProof.Test262.DateFieldThrow
