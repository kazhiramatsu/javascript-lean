import Test262SmFieldBindingSteps

/-!
Each block is fresh and self-contained. A throwing initializer must fail before installing a property. In positive blocks the first assertion must complete before rebinding and the second uses the original constructor through its alias.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

def sameError := EvalResult.Completion.thrown (.object HarnessSelf.initial.nodes.length)

def reject (p : Case) :=
  p.onClass && (!p.deferred && decide (run p.term (p.frame .pending) = some sameError))

def Rejected (p : Case) :=
  p.onClass = true ∧ p.deferred = false ∧
    Resolves (p.frame .pending) p.term sameError ∧
    Checked .reference HarnessSelf.initial (next .reference HarnessSelf.initial)

theorem reject_iff {p} : reject p = true ↔ Rejected p := by
  unfold reject
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,run_iff]
  constructor
  · rintro ⟨stat,now,res⟩
    exact ⟨stat,(Bool.not_eq_true' _).mp now,res,SmIntrinsicError.initial.checked .reference⟩
  · rintro ⟨stat,now,res,_⟩
    exact ⟨stat,(Bool.not_eq_true' _).mpr now,res⟩

theorem Rejected.noField {p} (caught : Rejected p) : first p = none := by
  have bad := run_iff.mpr caught.2.2.1
  unfold first init
  rw [caught.1,caught.2.1,bad];rfl

def successes (p : Case) (twice : Bool) : Option Unit := do
  let s ← first p
  guard (check p .bound s)
  if twice then
    let t ← again p s
    guard (check p .cleared t)

def Succeeded (p : Case) (twice : Bool) :=
  ∃ s, First p s ∧ Observed p .bound s ∧
    (twice = true → ∃ t, Second p s t ∧ Observed p .cleared t)

theorem successes_iff {p twice} : successes p twice = some () ↔ Succeeded p twice := by
  constructor
  · intro ok
    obtain ⟨s,start,ok⟩ := unpack ok
    obtain ⟨_,once,ok⟩ := unpack ok
    refine ⟨s,first_iff.mp start,check_iff.mp (guarded once),?_⟩
    intro yes
    cases yes
    obtain ⟨t,later,check⟩ := unpack ok
    exact ⟨t,again_iff.mp later,check_iff.mp (guarded check)⟩
  · rintro ⟨s,start,once,more⟩
    unfold successes
    rw [first_iff.mpr start]
    change (do guard (check p .bound s); if twice then
      let t ← again p s
      guard (check p .cleared t)) = some ()
    rw [check_iff.mpr once]
    cases twice with
    | false => rfl
    | true =>
      obtain ⟨t,second,seen⟩ := more rfl
      change (do let t ← again p s;guard (check p .cleared t)) = some ()
      rw [again_iff.mpr second]
      change guard (check p .cleared t) = some ()
      rw [check_iff.mpr seen];rfl

def Case.accept (c : Case) : Bool :=
    match c.finish with
    | .reference => reject c
    | .once => (successes c false).isSome
    | .again _ => (successes c true).isSome

def CheckedCase (p : Case) : Prop :=
  match p.finish with
  | .reference => Rejected p
  | .once => Succeeded p false
  | .again _ => Succeeded p true

theorem present {x : Option Unit} : x.isSome = true ↔ x = some () := by
  cases x with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some u => cases u; exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem accept_iff {p} : Case.accept p = true ↔ CheckedCase p := by
  rw [Case.accept,CheckedCase]
  cases p.finish with
  | reference => exact reject_iff
  | _ => exact present.trans successes_iff

end JsProof.Test262.SmFieldBinding
