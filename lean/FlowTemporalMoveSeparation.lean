import FlowTemporalMoveDeclare

/-!
Successful declaration rules force the source separation check.
The optional global calculatedStart cannot alias a lexical declaration.
This gives the reverse implication for the executable verifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}

open TemporalDay (found vacant Pending stays)
variable {e f : Env} {keys : List Key} {target : Object}

theorem vacant_key {kind : TopLevel.Kind}
    (declared : e.declare (.script strict) k kind = some f) : found e k = none := by
  unfold Env.declare at declared
  unfold found
  cases hit : TopLevel.find k e.locals with
  | none => rfl
  | some _ => rw [hit] at declared; cases declared

theorem pending (ok : TemporalDay.Declare (.script strict) e keys f) :
    vacant e keys ∧ Pending f keys ∧ stays e f := by
  induction ok with
  | done => exact ⟨(by intro _ bad; cases bad),⟨rfl,by intro _ bad; cases bad⟩,fun _ _ h => h⟩
  | @more mid ks final env k front _ ih =>
    have keyFree := vacant_key front
    have push : mid = env.push k ⟨none,false⟩ := by
      unfold Env.declare at front
      unfold found at keyFree
      rw [keyFree] at front
      cases front
      rfl
    subst mid
    obtain ⟨restFree,wait,keeps⟩ := ih
    have missing : k ∉ ks := by
      intro mem
      have zero := restFree k mem
      change TopLevel.find k ((k,_)::env.locals) = none at zero
      rw [TopLevel.find_head] at zero
      cases zero
    refine ⟨?_,⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true missing,wait.fresh⟩,?_⟩,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact keyFree
      · have diff : k ≠ q := fun eq => missing (eq.symm ▸ later)
        have zero := restFree q later
        change TopLevel.find q ((k,_)::env.locals) = none at zero
        rw [TopLevel.find_other _ diff] at zero
        exact zero
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact keeps _ _ (TopLevel.find_head _ _ _)
      · exact wait.waiting q later
    · intro q cell present
      have diff : k ≠ q := by
        intro equal
        subst q
        rw [keyFree] at present
        cases present
      exact keeps _ _ ((TopLevel.find_other _ diff _).trans present)

theorem separated_of_prepared (ok : Prepared strict xs target f) : separated xs = true := by
  obtain ⟨e,decl,vars⟩ := ok
  have wait := (pending decl).2.1
  rw [separated,globals]
  cases h : hoist xs with
  | false => exact wait.fresh
  | true =>
    rw [globals,h,ite_eq_left rfl] at vars
    cases vars with
    | more first _ =>
      have free := vacant_key first
      have missing : scratch ∉ names xs := by
        intro mem
        have hit := wait.waiting scratch mem
        rw [free] at hit
        cases hit
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true missing,wait.fresh⟩

theorem real_accepted {w : World S} {a : Calendars}
    (ok : Realized strict c xs r w a target) : verify c xs = true := by
  obtain ⟨_,_,_,_,_,decl,_,_,_,tested,ran⟩ := ok
  exact verify_iff.mpr ⟨separated_of_prepared decl,_,executes_iff.mpr ran,tested⟩

theorem verified_iff : Verified strict c xs ↔ verify c xs = true :=
  ⟨fun ok => real_accepted ok.concrete,fun ok => verified strict ok⟩

end JsProof.Test262.TemporalMoveComposition
