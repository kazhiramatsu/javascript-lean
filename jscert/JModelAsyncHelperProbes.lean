import JModelAsyncHelperLaunch

/-!
Each check commits its observation even on failure. The remaining checks run only after a successful probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Helper
open Test262 Flow.Linear FromSyncComposition
open AsyncFromHelpers (World Kind Log Site first adopt waiting succeed failure)
open AsyncFromHelpers (Probe checks observe checkAll exitLoop)

abbrev Task := Command AsyncFromHelpers.Kind Log

def examine (yes no : Task) : List Probe → Task
  | [] => yes
  | x :: xs =>
    (Flow.Linear.modify fun s => observe s x).bind fun _ =>
      if x.ok then examine yes no xs else no

theorem examine_eq (s : World) (yes no : Task) (xs : List Probe) :
    store (examine yes no xs) s =
      if (checkAll s xs).1 then store yes (checkAll s xs).2 else store no (checkAll s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [examine,store_prefix (modify_eq _ _),checkAll]
    dsimp only
    cases x.ok
    · rfl
    · exact ih _

theorem stops (s : World) (yes no : Task) {x : Probe} (rejected : x.ok = false)
    (xs : List Probe) :
    store (examine yes no (x :: xs)) s = store no (observe s x) := by
  rw [examine,store_prefix (modify_eq _ _),rejected]
  rfl

def verify (dst : Nat) := examine (settle dst succeed) (settle dst failure)

theorem verify_eq (s : World) (dst : Nat) (xs : List Probe) :
    store (verify dst xs) s =
      (checkAll s xs).2.settle dst (if (checkAll s xs).1 then succeed else failure) := by
  rw [verify,examine_eq,settle_eq,settle_eq]
  cases (checkAll s xs).1 <;> rfl

def finishLoop (p : AsyncFromHelpers.Program) (dst : Nat) : Task :=
  .read fun s =>
    let extra := match p.scenario with
      | .loop (.trap _) => [Probe.caught s.extra.caught]
      | _ => []
    verify dst (checks p s ++ extra)

theorem finish_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) :
    store (finishLoop p dst) s = AsyncFromHelpers.completeLoop p s dst := by
  unfold finishLoop AsyncFromHelpers.completeLoop
  rw [store_read]
  exact verify_eq _ _ _

def endCheck (src dst : Nat) (out : Async.Outcome) : Task :=
  .read fun s => fetch (s.answer src out) fun r =>
    match r with
    | .reject _ => settle dst out
    | .item v done => verify dst [.done done,.terminal v.value]

theorem end_eq (s : World) (src dst : Nat) (out : Async.Outcome) :
    store (endCheck src dst out) s = AsyncFromHelpers.terminal s src dst out := by
  rw [endCheck,store_read,store_fetch,AsyncFromHelpers.terminal]
  cases s.answer src out with
  | none => rfl
  | some r =>
    cases r with
    | reject => exact settle_eq _ _ _
    | item => exact verify_eq _ _ _

def identityProbe (p : AsyncFromHelpers.Program) (dst : Nat) (out : Async.Outcome) : Task :=
  fetch (AsyncFromHelpers.expectedCtor p.scenario) fun expected =>
    let actual := match out with
      | .fulfilled _ => none
      | .rejected e => p.constructor e
    verify dst [.constructor actual expected]

theorem constructor_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) (out : Async.Outcome) :
    store (identityProbe p dst out) s = AsyncFromHelpers.examine p s dst out := by
  unfold identityProbe AsyncFromHelpers.examine
  rw [store_fetch]
  cases AsyncFromHelpers.expectedCtor p.scenario with
  | none => rfl
  | some expected =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [verify_eq,checkAll]
    generalize Probe.constructor _ expected = q
    cases q.ok <;> rfl

end JsProof.JSCert.Registered.Helper
