import FlowClassStringLoopTerms

/-! Resolve indexOf before constructing its arguments. The optional
    one-step position shift uses the same exact increment as the loop.
    The VM invocation includes the three ordered coercion events. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringIndexLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (ops)
open StringCalls.LoopFlow (obtainMethod applied)
open Strings.Series (Generated Sum Singleton units answer fromCode)
variable {s q : Text} {p : Program} {k n i : Nat}

open StringCalls.LoopFlow (fixed)

def position (k : Nat) : Strings.Series.Origin → Code Nat
  | .zero => .done 0
  | .current => .done k
  | .next => add k 1

theorem counter_bound (valid : Valid p) (inside : k < p.count) :
    p.low+k+1 ≤ 65536 ∧ k+1 ≤ 65536 := by
  have high : p.low+(k+1) ≤ 65536 :=
    Nat.le_trans (Nat.add_le_add_left inside p.low)
      (Nat.le_trans (Nat.le_of_eq valid.finish) valid.high)
  exact ⟨high,Nat.le_trans (Nat.le_add_left ..) high⟩

theorem position_run {h} (valid : Valid p) (inside : k < p.count) :
    Runs machine (position k p.start) h (p.start.offset k) h := by
  cases p.start with
  | zero | current => exact .done
  | next => exact (add_exact (counter_bound valid inside).2 _).1

def args (p : Program) (i k : Nat) : Code (List V) :=
  (query i p.width).bind fun q =>
  (position k p.start).bind fun atIndex =>
  .done [.primitive (.text q),.primitive (.number (.ofNat atIndex))]

def search (p : Program) (i k : Nat) :=
  StringCalls.LoopFlow.invoke (.search .indexOf) receiver (args p i k)

theorem searched {d} (valid : Valid p) (inside : k < p.count)
    (gen : Generated (p.low+k) p.width q) (hit : Invoked p.subject q (p.start.offset k) d) :
    Runs machine (search p (p.low+k) k) (heap p.subject) d (heap p.subject) := by
  have arg : Runs machine (args p (p.low+k) k) (heap p.subject)
      [.primitive (.text q),.primitive (.number (.ofNat (p.start.offset k)))] (heap p.subject) :=
    .bind (generated gen (valid.window inside)) (.bind (position_run valid inside) .done)
  exact StringCalls.LoopFlow.invoked (installed p.subject).2 arg hit

def test (p : Program) (i k : Nat) : Code Unit :=
  (search p i k).bind fun d => expectTrue (Harness.strict d (answer k p.miss))

theorem test_iff {t} (valid : Valid p) (inside : k < p.count) :
    Runs machine (test p (p.low+k) k) (heap p.subject) () t ↔
      Observed p k ∧ t = heap p.subject := by
  rw [test,Runs.bind_iff]
  constructor
  · rintro ⟨d,u,call,check⟩
    have gen := Strings.Series.generated valid.2.2.2.1 (valid.window inside)
    obtain ⟨rfl,rfl⟩ := fixed call (searched valid inside gen (valid.call inside))
    obtain ⟨strict,eq⟩ := (Confirms.test ..).run.mp check
    exact ⟨⟨_,_,gen,valid.call inside,strict⟩,eq⟩
  rintro ⟨⟨q,d,gen,hit,eq⟩,rfl⟩
  exact ⟨_,_,searched valid inside gen hit,(Confirms.test ..).run.mpr ⟨eq,rfl⟩⟩

end JsProof.Test262.StringIndexLoop.WindowFlow
