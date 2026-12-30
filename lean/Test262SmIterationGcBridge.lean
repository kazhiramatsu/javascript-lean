import Test262SmIterationGcStep

/-!
For a pristine inner generator, return yield* forwards every suspended request. The initial actual next argument is undefined. An injected throw at suspendedStart never creates the inner generator. The yielded object identity is forwarded exactly and a final completion creates a fresh outer result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

def record : YieldDelegate.Record := ⟨10,.object 12⟩

def answer (j : Nat) : Output → YieldDelegate.Response
  | .result .. => .ok (.object j)
  | .thrown v => .error (.user v)

def outcome (j : Nat) : Output → YieldDelegate.Exit
  | .result _ false => .yield record j
  | .result v true => .normal v
  | .thrown v => .abrupt (.user v)

-- Return the actual method and argument as the state. A second method
-- call with this receiver has no transition.
def dispatch (j : Nat) (a : Output) : YieldDelegate.Host (Option Query)
  | none,.get 10 .iterator => some (.ok (.object 11),none)
  | none,.call .iterator 10 (.object 11) [] => some (.ok (.object 10),none)
  | none,.get 10 .next => some (.ok (.object 12),none)
  | none,.get 10 .raise => some (.ok (.object 13),none)
  | none,.call (.method .next) 10 (.object 12) [x] => some (answer j a,some (.next x))
  | none,.call (.method .raise) 10 (.object 13) [.object i] => some (answer j a,some (.raise i))
  | some q,.get _ .done =>
    match a with
    | .result _ done => some (.ok (flag done),some q)
    | _ => none
  | some q,.get _ .value =>
    match a with
    | .result v true => some (.ok v,some q)
    | _ => none
  | _,_ => none

def Passed (p : YieldDelegate.Phase) (arg : Query) (a : Output) :=
  ∀ j : Nat, ∃ trace, YieldDelegate.Trace (dispatch j a) none p
    ⟨outcome j a,some arg,trace⟩

theorem started (a : Output) : Passed (.method 10) (.next .undef) a := by
  intro j
  cases a with
  | result v b => cases b <;> exact ⟨_,YieldDelegate.transact_iff.mp rfl⟩
  | thrown => exact ⟨_,YieldDelegate.transact_iff.mp rfl⟩

theorem forwarded (q : Query) (a : Output) :
    Passed (YieldDelegate.resume record q.message) q a := by
  intro j
  cases q <;> cases a with
  | result v b => cases b <;> exact ⟨_,YieldDelegate.transact_iff.mp rfl⟩
  | thrown => exact ⟨_,YieldDelegate.transact_iff.mp rfl⟩

inductive Bridge : State → Query → Output → State → Prop where
  | early : Bridge ⟨.start b,n⟩ (.raise e) (.thrown (.object e)) ⟨.closed,n⟩
  | first : Step ⟨.start b,n⟩ (.next .undef) a t →
      Passed (.method 10) (.next .undef) a → Bridge ⟨.start b,n⟩ (.next sent) a t
  | later : Step ⟨.paused k,n⟩ q a t → Passed (YieldDelegate.resume record q.message) q a →
      Bridge ⟨.paused k,n⟩ q a t
  | done : Step ⟨.closed,n⟩ q a t → Bridge ⟨.closed,n⟩ q a t

theorem bridge_iff : Step s q a t ↔ Bridge s q a t := by
  constructor
  · intro run
    obtain ⟨phase,n⟩ := s
    cases phase with
    | closed => exact .done run
    | paused => exact .later run (forwarded _ _)
    | start b =>
      cases q with
      | next v =>
        exact .first (step_iff.mp ((first_ignored b .undef v n).trans (step_iff.mpr run)))
          (started a)
      | raise i =>
        cases run.unique (untouched b i n)
        exact .early
  · intro run
    cases run with
    | early => exact untouched _ _ _
    | first hit _ => exact step_iff.mp (step_iff.mpr hit)
    | later hit _ | done hit => exact hit

theorem terminal_result {S : Type} (h : Heap S) (x : V) :
    ∃ i t j u, Fields h x true i t ∧ Fields t x true j u ∧ i ≠ j := by
  obtain ⟨i,t,a⟩ := materialize h x true
  obtain ⟨j,u,b⟩ := materialize t x true
  exact ⟨i,t,j,u,a,b,(different a b).symm⟩

end JsProof.Test262.SmIterationGc
