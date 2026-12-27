import Test262AsyncParamsTotal
import Test262AsyncParamsFacts

/-! Async observers demand a native promise, an accepted constructor or
    fulfillment, the exact counter assertions, and one successful report. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams
open AsyncDelegate (Machine Runs clean)

def parse (ts : Tokens) : Option Program := do
  let p ← readProgram ts
  guard p.isAsync
  return p

theorem source {ts : Tokens} {p : Program} (found : parse ts = some p) :
    readProgram ts = some p ∧ p.isAsync = true ∧ p.valid = true := by
  rw [parse] at found
  obtain ⟨model,parsed,rest⟩ := AsyncEdge.bind_some found
  obtain ⟨_,guarded,done⟩ := AsyncEdge.bind_some rest
  cases done
  exact ⟨parsed,AsyncEdge.guard_true guarded,source_accepts parsed⟩

def native : Completion → Option Native
  | .promise n => some n
  | _ => none

theorem native_iff (c : Completion) (n : Native) :
    native c = some n ↔ c = .promise n := by cases c <;> simp [native]

def Program.check (p : Program) : Bool :=
  (evaluate p).any fun e =>
    observed p e &&
    (listener p.observation).any fun l =>
      (native (completed p e)).any fun n =>
        checkQueue n l (countOK p e)

def Program.Contract (p : Program) (e : Evaluation) : Prop :=
  Satisfied p e ∧ ∃ l n, listener p.observation = some l ∧
    completed p e = .promise n ∧ l.describes n

private theorem any_true {α : Type} (a : Option α) (f : α → Bool) :
    a.any f = true ↔ ∃ x, a = some x ∧ f x = true := by
  cases a with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some x =>
    constructor
    · intro h; exact ⟨x,rfl,h⟩
    · rintro ⟨_,h,q⟩; cases h; exact q

theorem Program.check_contract {p : Program} {e : Evaluation}
    (valid : p.valid = true) (ran : evaluate p = some e) :
    p.check = true ↔ p.Contract e := by
  rw [Program.check,ran,Option.any_some,Bool.and_eq_true,observed_iff valid ran,any_true]
  constructor
  · rintro ⟨external,l,sub,handlers⟩
    obtain ⟨n,returned,done⟩ := (any_true _ _).mp handlers
    obtain ⟨assertion,count⟩ := (queue_iff _ _ _).mp done
    exact ⟨⟨(count_iff valid e).mp count,external⟩,l,n,sub,
      (native_iff _ _).mp returned,assertion⟩
  · rintro ⟨⟨count,external⟩,l,n,sub,returned,assertion⟩
    exact ⟨external,l,sub,(any_true _ _).mpr
      ⟨n,(native_iff _ _).mpr returned,(queue_iff _ _ _).mpr
        ⟨assertion,(count_iff valid e).mpr count⟩⟩⟩

structure Execution (p : Program) (e : Evaluation)
    (l : Listener) (n : Native) (s t : Machine) : Prop where
  common : Facts p e
  sub : listener p.observation = some l
  returned : completed p e = .promise n
  opened : launch n l = some s
  ran : Runs s (plan n l (countOK p e)) t
  drained : clean t
  notified : deliveries n l (countOK p e) = [Async.undef]

def Program.Passes (p : Program) : Prop :=
  ∃ e l n s t, Execution p e l n s t

theorem Program.check_iff {p : Program} (valid : p.valid = true) :
    p.check = true ↔ p.Passes := by
  constructor
  · intro ok
    obtain ⟨e,ran⟩ := evaluation_exists valid
    obtain ⟨checks,l,n,sub,returned,assertion⟩ := (Program.check_contract valid ran).mp ok
    obtain ⟨s,t,opened,steps,done⟩ := total n l (countOK p e)
    exact ⟨e,l,n,s,t,facts valid ran checks,sub,returned,opened,steps,done.drained,
      (delivered_iff _ _ _).mpr ⟨assertion,(count_iff valid e).mpr checks.1⟩⟩
  · rintro ⟨e,l,n,s,t,h⟩
    exact (Program.check_contract valid h.common.computed).mpr
      ⟨h.common.checked,l,n,h.sub,h.returned,((delivered_iff _ _ _).mp h.notified).1⟩

theorem Program.refuted {p : Program} (valid : p.valid = true) (failed : p.check = false) :
    ∃ e, evaluate p = some e ∧ ¬ p.Contract e := by
  obtain ⟨e,ran⟩ := evaluation_exists valid
  refine ⟨e,ran,fun h => ?_⟩
  exact Bool.false_ne_true (failed.symm.trans ((Program.check_contract valid ran).mpr h))

end JsProof.Test262.AsyncParams
