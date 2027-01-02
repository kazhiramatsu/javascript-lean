import FlowClassStringLoopCall
import Test262StringIndexLoop

/-! Generate a query left to right. Each term first resolves
    String.fromCharCode. Offset addition and ToUint16 precede
    concatenation, and all successful calls leave the same heap. -/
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

set_option exponentiation.threshold 4096

def add (a b : Nat) : Code Nat :=
  if a+b ≤ 65536 then .done (a+b) else .blocked "outside the exact unit range"

theorem add_exact {a b : Nat} (small : a+b ≤ 65536) (h : World) :
    Runs machine (add a b) h (a+b) h ∧ Sum a b := by
  rw [add,ite_eq_left small]
  exact ⟨.done,Strings.Series.addition small⟩

def term (arg : Code Nat) : Code Text :=
  (get 35 staticKey).bind fun out =>
  (expectTrue (decide (out = .normal (.object 34)))).bind fun _ =>
  arg.bind fun v => fetch (fromCode (.ofNat v)) .done

theorem term_iff {arg} (number : Runs machine arg (heap s) i (heap s)) (single : Singleton i) :
    Runs machine (term arg) (heap s) q (heap s) ↔ q = [i] := by
  have got : Runs machine (get 35 staticKey) (heap s) (.normal (.object 34)) (heap s) :=
    Flow.Linear.runs_iff.mpr ((get_effect ..).trans (Objects.get_iff.mp (installed s).1))
  have hit : Runs machine (term arg) (heap s) [i] (heap s) := by
    refine .bind got (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩) (.bind number ?_))
    rw [single.2.2.2]
    exact .done
  exact ⟨fun ok => (StringCalls.LoopFlow.fixed ok hit).1,fun eq => eq.symm ▸ hit⟩

def query (i : Nat) : Nat → Code Text
  | 0 => .blocked "empty query"
  | 1 => term (.done i)
  | n + 2 =>
    (query i (n+1)).bind fun before =>
    (term (add i (n+1))).bind fun after => .done (before ++ after)

theorem generated (gen : Generated i n q) (before : i + n ≤ 65536) :
    Runs machine (query i n) (heap s) q (heap s) := by
  induction gen with
  | one single => exact (term_iff .done single).mpr rfl
  | @next w txt previous _ single ih =>
    have enough : i + w ≤ 65536 := Nat.le_of_succ_le before
    cases w with
    | zero => cases previous
    | succ w =>
      exact .bind (ih enough) (.bind
        ((term_iff (add_exact enough _).1 single).mpr rfl) .done)

theorem query_iff {u} (inside : k < p.count) (valid : Valid p) :
    Runs machine (query (p.low+k) p.width) (heap s) q u ↔
    Generated (p.low+k) p.width q ∧ u = heap s := by
  have course := valid.window inside
  have ok := Strings.Series.generated valid.2.2.2.1 course
  constructor
  · intro ran
    obtain ⟨rfl,rfl⟩ := StringCalls.LoopFlow.fixed ran (generated ok course)
    exact ⟨ok,rfl⟩
  rintro ⟨gen,rfl⟩; exact generated gen course

end JsProof.Test262.StringIndexLoop.WindowFlow
