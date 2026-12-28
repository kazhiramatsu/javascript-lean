import Test262WhileGuardMachine

/-!
Reason directly about saved effects and exceptions. Shifting a successful initial test to a do-while run uses the updated store. In particular the body may itself exit before any further test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLoop
open ClassicFor (Final Loop Next Trace)
open ForOf (Exit Scalar)
open JsProof.Objects.Properties (truthy)

variable {S : Type} {m : Code S} {labels : List String} {s t u : S}
  {order : Order} {e : Exit} {a : Objects.Value} {r : Final S} {n : Nat}

theorem pre_test : Execution .pre m labels n s r ↔
    ClassicFor.Execution m.machine labels n s r := by
  rw [equivalent]
  constructor
  · exact fun h => ⟨_,.ready rfl rfl,h⟩
  · rintro ⟨p,begin,tr⟩
    have q : enter .pre m labels s = p := ClassicFor.begin_iff.mpr begin
    rw [q]
    exact tr

theorem test_false (read : m.test s = (.ok a,t)) (no : truthy a = false) :
    Execution .pre m labels 1 s ⟨.test,.normal (some .undef),t⟩ :=
  ⟨_,.before,.next (.no read no) .done⟩

theorem test_throw {x} (fail : m.test s = (.error x,t)) :
    Execution .pre m labels 1 s ⟨.test,.raised x,t⟩ :=
  ⟨_,.before,.next (.abrupt fail) .done⟩

theorem post_exit (ran : m.body s = (e,t)) (stop : e.continues labels = false) :
    Execution .post m labels 0 s ⟨.body,e.fill (some .undef),t⟩ :=
  ⟨_,.stop ran stop,.done⟩

theorem post_test (ran : m.body s = (e,t)) (go : e.continues labels = true)
    (read : m.test t = (.ok a,u)) (no : truthy a = false) :
    Execution .post m labels 1 s ⟨.test,.normal (some (e.carried .undef)),u⟩ :=
  ⟨_,.guards ran go,.next (.no read no) .done⟩

theorem post_throw {x} (ran : m.body s = (e,t)) (go : e.continues labels = true)
    (fail : m.test t = (.error x,u)) :
    Execution .post m labels 1 s ⟨.test,.raised x,u⟩ :=
  ⟨_,.guards ran go,.next (.abrupt fail) .done⟩

theorem shift (read : m.test s = (.ok a,t)) (yes : truthy a = true) :
    m.machine.step labels .undef s = enter .post m labels t := by
  rw [Loop.step]
  have first : m.machine.test s = (.ok a,t) := read
  rw [first]
  dsimp only
  rw [yes]
  rfl

/-- A successful first test gives precisely the do-while execution on
the post-test store, with one extra test charged. -/
theorem shifted (read : m.test s = (.ok a,t)) (yes : truthy a = true) :
    Execution .pre m labels (n+1) s r ↔ Execution .post m labels n t r := by
  rw [equivalent,equivalent]
  constructor
  · intro tr
    cases tr with
    | next first more =>
      rw [← shift read yes,first.evaluate]
      exact more
  · intro tr
    exact .next (ClassicFor.tick_iff.mp (shift read yes)) tr

/-- A continuing body which preserves a live invariant under the
successful test admits no bounded termination certificate. -/
theorem no_exit {I : S → Prop} (initial : I s)
    (active : ∀ z, I z → ∃ x u e w, m.test z = (.ok x,u) ∧ truthy x = true ∧
      m.body u = (e,w) ∧ e.continues labels = true ∧ I w) :
    ¬Execution .pre m labels n s r := by
  have invariant : ClassicFor.Productive m.machine labels I := by
    intro z live v
    obtain ⟨_,u,e,w,guardResult,yes,body,go,held⟩ := active z live
    exact ⟨e.carried v,w,.loop (e := e) guardResult yes body go rfl rfl,held⟩
  exact fun run => invariant.no_exit (.ready rfl rfl) initial (pre_test.mp run)

end JsProof.Test262.WhileLoop
