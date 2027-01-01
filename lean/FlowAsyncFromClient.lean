import FlowAsyncFromChain
import Test262AsyncFromSyncClient

/-! The nested request is issued by its fulfillment handler. A failed
observation rejects the current destination immediately. Only a complete
successful observation sequence can initiate a final next request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
open AsyncFromSync (ClientLog World Observation Generator unit)

abbrev Action := Command AsyncFromSync.Kind ClientLog

def notice (dst : Nat) (v : Async.Value) : Action :=
  .read fun s =>
    .write {s with extra := {s.extra with reports := s.extra.reports ++ [v]}}
      (settle dst unit)

theorem notice_eq (s : World) (dst : Nat) (v : Async.Value) :
    store (notice dst v) s = AsyncFromSync.notice s dst v :=
  settle_eq _ _ _

theorem request_then (s : World) (g : Generator) (q : Request) (a b : AsyncFromSync.Kind) (dst : Nat) :
    store (followed g q a b dst unit) s =
      (do let (id,t) ← s.request g q
          let u ← AsyncFromSync.chain t id a b
          u.settle dst unit) := by
  rw [followed_eq]
  cases s.request g q with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [chain_eq,AsyncFromSync.chain]

def checks (g : Generator) (dst : Nat) (again : Bool) : List Observation → Action
  | [] =>
    if again then followed g AsyncFromSync.next (.compare (.completed .undef) false) .notify dst unit
    else settle dst unit
  | o :: rest => .read fun s =>
    .write (AsyncFromSync.record s o)
      (if o.ok then checks g dst again rest else settle dst (.rejected (.testError 2)))

theorem checks_eq (g : Generator) (dst : Nat) (again : Bool) (xs : List Observation) (s : World) :
    store (checks g dst again xs) s = AsyncFromSync.runChecks g dst again s xs := by
  induction xs generalizing s with
  | nil =>
    rw [checks,AsyncFromSync.runChecks]
    cases again with
    | false => exact settle_eq _ _ _
    | true => exact request_then _ _ _ _ _ _
  | cons x xs ih =>
    rw [checks,AsyncFromSync.runChecks]
    cases x.ok with
    | false => exact settle_eq _ _ _
    | true => exact ih _

def reply (g : Generator) (src dst : Nat) (k : AsyncFromSync.Kind) (out : Async.Outcome) : Action :=
  match k with
  | .notify => match out with
    | .fulfilled v | .rejected v => notice dst v
  | .rescue => match out with
    | .fulfilled _ => settle dst out
    | .rejected v => notice dst v
  | .openNested q test => match out with
    | .fulfilled _ => followed g q (.compare test true) .rescue dst unit
    | .rejected _ => settle dst out
  | .compare test again => .read fun s =>
    fetch (s.answer src out) fun r => match test.observe r with
    | .ok xs => checks g dst again xs
    | .error v => settle dst (.rejected v)

def client (g : Generator) : Handler AsyncFromSync.Kind ClientLog :=
  fun src dst k out => .read fun s =>
    .write {s with extra := {s.extra with reactions := s.extra.reactions ++ [k]}}
      (reply g src dst k out)

theorem client_ok (g : Generator) : Handles (client g) (AsyncFromSync.handle g) := by
  intro s src dst k out
  rw [client,store_read,store_write]
  unfold AsyncFromSync.handle
  dsimp only
  generalize ({s with extra := {s.extra with reactions := s.extra.reactions ++ [k]}} : World) = t
  cases k with
  | notify => cases out <;> exact notice_eq _ _ _
  | rescue =>
    cases out with
    | fulfilled => exact settle_eq _ _ _
    | rejected => exact notice_eq _ _ _
  | openNested =>
    cases out with
    | fulfilled => exact request_then _ _ _ _ _ _
    | rejected => exact settle_eq _ _ _
  | compare test again =>
    rw [reply,store_read,store_fetch]
    dsimp only
    cases t.answer src out with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases test.observe r with
      | ok => exact checks_eq _ _ _ _ _
      | error => exact settle_eq _ _ _

end JsProof.Test262.FromSyncComposition
