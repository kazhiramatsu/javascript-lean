import Instance

/- Independent regression goals for the reviewed example only. The generic
   parser, search, verifier and replayer never import these statements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
open JsProof Checked

namespace Example

def quotient := (lookup program "quotient").getD default
def guarded := (lookup program "guarded").getD default
def eager := (lookup program "eager").getD default
def answer (x : Int) : Completion := .ret (.big (if x = 0 then 0 else Int.tdiv 42 x))
def calls (x : Int) : History := if x = 0 then [] else [⟨"quotient", [.big x]⟩]

-- At the boundary, a terminal state is observable without a further step.
example : run program 10 (start guarded [.big 1]) = .exhausted := rfl
example : run program 11 (start guarded [.big 1]) =
    .done (.ret (.big 42)) [⟨"quotient", [.big 1]⟩] := rfl
example : run program 4 (start eager [.big 0]) = .exhausted := rfl
example : run program 5 (start eager [.big 0]) = .done .rangeError [] := rfl

theorem declarations :
    Bound "guarded.mjs" source spec program ∧
    program.map (fun f => (f.name, f.offset, f.exported)) =
      [("quotient", 0, false), ("guarded", 44, true), ("eager", 103, true)] :=
  ⟨binding, rfl⟩

theorem quotient_pre (x : Int) : Admits quotient [.big x] ↔ x ≠ 0 := by
  change ([Kind.bigint] = [Kind.bigint] ∧ some (!decide (x = 0)) = some true) ↔ x ≠ 0
  by_cases h : x = 0
  · subst_vars; exact ⟨fun a => (by cases a.2), fun n => False.elim (n rfl)⟩
  · exact ⟨fun _ => h, fun _ => ⟨rfl, by rw [decide_eq_false h]; rfl⟩⟩

theorem quotient_all (x : Int) (h : x ≠ 0) :
    Admits quotient [.big x] ∧
    expected quotient [.big x] = some (.ret (.big (Int.tdiv 42 x))) ∧
    Exec program (start quotient [.big x]) (.ret (.big (Int.tdiv 42 x))) [] := by
  refine ⟨(quotient_pre x).mpr h, ?_, sound (n := 5) ?_⟩
  all_goals simp (config := {ground := true}) only [quotient, lookup, program, List.find?,
    expected, interpret, atIndex, Option.map_some, start, List.zip_cons_cons, List.lookup,
    run, tick, stop, calculate, h, ↓reduceIte]

theorem guarded_all (x : Int) :
    Admits guarded [.big x] ∧ expected guarded [.big x] = some (answer x) ∧
    Exec program (start guarded [.big x]) (answer x) (calls x) := by
  refine ⟨⟨rfl,rfl⟩, ?_, sound (n := 12) ?_⟩
  all_goals by_cases h : x = 0
  all_goals try subst x; rfl
  all_goals simp (config := {ground := true}) only [guarded, lookup, program, List.find?,
    expected, interpret, atIndex, Option.map_some, start, List.zip_cons_cons, List.lookup,
    run, tick, stop, calculate, h, ↓reduceIte, answer, calls, Value.truth, Value.eqv, enter,
    ne_eq, not_false_eq_true, decide_true, decide_false, Bool.not_false, List.reverse_cons,
    List.reverse_nil, List.nil_append]

-- Quantify over every reachable prefix, including any suspended call.
theorem guard_establishes_pre (x : Int) (t : State) (inv : Invocation)
    (path : Path program (start guarded [.big x]) t) (hit : inv ∈ t.history) :
    x ≠ 0 ∧ inv = ⟨"quotient", [.big x]⟩ ∧ Admits quotient inv.args := by
  have mem : inv ∈ calls x := history_mono (prefix_exec path (guarded_all x).2.2) hit
  by_cases h : x = 0
  · subst_vars; cases mem
  · rw [calls, ite_eq_right h] at mem
    have eq := List.mem_singleton.mp mem
    exact ⟨h, eq, eq.symm ▸ (quotient_pre x).mpr h⟩

theorem eager_zero :
    expected eager [.big 0] = some (.ret (.big 0)) ∧
    Exec program (start eager [.big 0]) .rangeError [] ∧
    Counterexample program eager [.big 0] .rangeError ∧ ¬Valid program eager := by
  have thrown : Exec program (start eager [.big 0]) .rangeError [] := sound (n := 5) rfl
  have bad : Counterexample program eager [.big 0] .rangeError :=
    ⟨⟨rfl, rfl⟩, ⟨[], thrown⟩, by decide +kernel⟩
  exact ⟨rfl, thrown, bad, refute bad⟩

end Example

#print axioms Example.declarations
#print axioms Example.quotient_pre
#print axioms Example.quotient_all
#print axioms Example.guarded_all
#print axioms Example.guard_establishes_pre
#print axioms Example.eager_zero
