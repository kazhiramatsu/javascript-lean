import Test262Reaction
import Test262ObjectValues

/-!
ECMA-262 (2025) §§27.5.3.7, 27.6.3.5, 27.6.3.8 and 27.7.5.3.
Await inside Yield enqueues the producer. The producer resolves the
pending iterator request and queues a distinct consumer. Silent jobs
associated with adoption are removed only in a separately checked
projection. The concrete queue includes them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
/-- Observable resumption points of the asynchronous generator client. -/
inductive Pulse where
  | yieldValue (n : Nat)
  | consume (n : Nat)
  | counter (n : Nat)
  | report
  deriving DecidableEq

inductive Entry where
  | text (s : Values.Text)
  | number (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def text (s : String) := Entry.text (GeneratorMeta.ascii s)

/-- Every source counter is at most eight. The digit computation
is used only in this range. -/
def decimal (tag : String) (n : Nat) :=
  Entry.text (GeneratorMeta.ascii tag ++ [48+n])

def promised (n : Nat) := decimal "Promise: " n
def awaited (n : Nat) := decimal "Await: " n

def emitted : Pulse → List Entry
  | .counter n => [promised n]
  | .consume (n+1) => [awaited (n+1)]
  | _ => []

def producer : Nat → Pulse
  | 0 => .consume 0
  | n+1 => .yieldValue (n+1)

def timer : Nat → Pulse
  | 0 => .report
  | n+1 => .counter n

def generated : Pulse → List Pulse
  | .yieldValue n => [.consume n]
  | .consume 0 => []
  | .consume (n+1) => [producer n]
  | .counter n => [timer n]
  | .report => []

def active : Reactions.Engine (List Pulse) Pulse :=
  ⟨id,List.tail,fun t j => some (t ++ generated j)⟩

def front (n : Nat) := [producer n,timer (n*2)]

def schedule : Nat → List Pulse
  | 0 => [.consume 0,.report]
  | n+1 => .yieldValue (n+1) :: .counter (n*2+1) :: .consume (n+1) ::
      .counter (n*2) :: schedule n

theorem cycle (n : Nat) :
    Reactions.Runs active (front n) (schedule n) [] := by
  induction n with
  | zero =>
    exact .next (js := [.report]) (t := [.report]) rfl rfl
      (.next (js := []) (t := []) rfl rfl (.idle rfl))
  | succ n ih =>
    rw [schedule,front,Nat.succ_mul]
    exact .next (js := [.counter (n*2+1)]) (t := [.counter (n*2+1),.consume (n+1)]) rfl rfl
      (.next (js := [.consume (n+1)]) (t := [.consume (n+1),.counter (n*2)]) rfl rfl
      (.next (js := [.counter (n*2)]) (t := [.counter (n*2),producer n]) rfl rfl
      (.next (js := [producer n]) (t := front n) rfl rfl ih)))

theorem length (n : Nat) : (schedule n).length = 2+n*4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schedule,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih,
      Nat.succ_mul,← Nat.add_assoc 2]

end JsProof.Test262.Interleaved
