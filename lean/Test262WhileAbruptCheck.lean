import Test262WhileAbruptCatch

/-!
The postcondition checks the specific exception identity or numeric value, a normal handler exit and the actual comparison against the outer binding. The break case additionally requires the carried value of the expression statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileAbrupt
open ForOf (Scalar Fault Exit)
open ClassicFor (Final)

def matched (handler : Handler) (fault : Fault) (r : Final Store) : Bool :=
  decide (r.exit = .raised fault) &&
    decide (afterTry handler r.exit r.state = (.normal (some .undef),r.state))

def Matched (handler : Handler) (fault : Fault) (r : Final Store) : Prop :=
  r.exit = .raised fault ∧
    afterTry handler r.exit r.state = (.normal (some .undef),r.state)

theorem matched_iff : matched h f r = true ↔ Matched h f r := by
  unfold matched Matched
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

def refCheck (x : Scalar) (r : Final Store) : Bool :=
  matched .rethrowTest reference r && r.state.before.isSome &&
    same (r.state.before.getD .undef) x

def RefCheck (x : Scalar) (r : Final Store) : Prop :=
  (Matched .rethrowTest reference r ∧ r.state.before.isSome = true) ∧
    same (r.state.before.getD .undef) x = true

def post (r : Final Store) : Program → Bool
  | .missingName _ x | .pre _ _ x | .post _ _ x => refCheck x r
  | .iife n _ caught x =>
    matched (.number caught) (.thrownNumber n) r && r.state.before.isNone &&
    same (typeName r.state.before) x
  | .jump _ _ _ v _ x y =>
    decide (r.exit = .stop none (some v)) && decide (r.state.before = some v) &&
      same (r.state.before.getD .undef) x && same (typeName (some r.state.after)) y

def Post (r : Final Store) : Program → Prop
  | .missingName _ x | .pre _ _ x | .post _ _ x => RefCheck x r
  | .iife n _ caught x =>
    (Matched (.number caught) (.thrownNumber n) r ∧ r.state.before.isNone = true) ∧
    same (typeName r.state.before) x = true
  | .jump _ _ _ v _ x y =>
    ((r.exit = .stop none (some v) ∧ r.state.before = some v) ∧
      same (r.state.before.getD .undef) x = true) ∧ same (typeName (some r.state.after)) y = true

theorem post_iff : post r p = true ↔ Post r p := by
  cases p <;> simp only [post,Post,refCheck,RefCheck,Bool.and_eq_true,matched_iff,decide_eq_true_eq]

def check (p : Program) : Bool :=
  match WhileLoop.run p.order p.code [] 1 p.start with
  | some r => post r p
  | none => false

def Observed (p : Program) : Prop :=
  p.Dead ∧ ∃ n r, n ≤ 1 ∧ WhileLoop.Execution p.order p.code [] n p.start r ∧ Post r p

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases done : WhileLoop.run p.order p.code [] 1 p.start with
    | none => rw [done] at h;cases h
    | some r =>
      rw [done] at h
      obtain ⟨n,ok,ran⟩ := WhileLoop.run_iff.mp done
      exact ⟨p.never_called,n,r,ok,ran,post_iff.mp h⟩
  · rintro ⟨_,_,r,ok,ran,h⟩
    rw [check,(ran.exact 1).1.mpr ok]
    exact post_iff.mpr h

theorem after_break {order a b v tail x y}
    (ok : Observed (.jump order a b v tail x y)) :
    ∃ r : Final Store, r.exit.finish = .normal (some v) ∧ r.state.before = some v ∧
      same v x = true ∧ same (typeName (some r.state.after)) y = true := by
  obtain ⟨_,_,r,_,_,h⟩ := ok
  have ⟨⟨⟨abrupt,first⟩,left⟩,right⟩ := h
  rw [first] at left
  exact ⟨r,by rw [abrupt];rfl,first,left,right⟩

end JsProof.Test262.WhileAbrupt
