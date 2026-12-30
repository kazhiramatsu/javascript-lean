import Test262AwaitReactionBody

/-!
Job history and exact settlements for the source-level asyncTest wrapper. The probe count, ordered operands, identity-bearing result, saved variable and zero-argument helper report must all match.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitReaction
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open Deferred (Batch Driver Transition Execution)

inductive Tag where
  | thenJob (capability : Nat) (body : Handler)
  | resume
  | report
  deriving Repr, DecidableEq

abbrev Job := Async.Job Tag
abbrev Ops := List (Batch Tag)

structure Data where
  localX : Async.Value
  comparisons : List Check := []
  reports : List (List Async.Value) := []
  path : List Job := []
  deriving Repr, DecidableEq

abbrev Task := Option (Data × Ops)
abbrev State := World Tag Data

def start (p : Program) : Data × Ops :=
  let saved := prepare p
  (⟨saved.localX,[],[],[]⟩,
    .sync [.alloc] :: suspend 1 .thenJob .resume saved.input ++ [.sync [.alloc,.on 0 .report]])

def reportArgs : Async.Outcome → List Async.Value
  | .fulfilled _ => []
  | .rejected e => [e]

def act (p : Program) (d : Data) : Job → Task
  | (.thenJob i f,.fulfilled v) => do
    let result ← dispatch i 0 f v
    pure (d,[.sync [.settle i result]])
  | (.thenJob ..,.rejected _) => none
  | (.resume,r) => do
    let (seen,out) ← probes p d.localX r
    pure ({d with comparisons := d.comparisons ++ seen},[.sync [.settle 0 out]])
  | (.report,r) => some ({d with reports := d.reports ++ [reportArgs r]},[.sync [.settle 2 unitResult]])

def next (p : Program) (_ : Nat) (d : Data) (j : Job) : Task := do
  let (u,ops) ← act p d j
  pure ({u with path := d.path ++ [j]},ops)

def Program.outcome : Program → Async.Outcome
  | .raised | .rejected => abrupt
  | .inert _ => .fulfilled receiver
  | .delivered n _ | .product _ n _ | .postfix n _ _ => .fulfilled (numeric n)
  | .disjunction .. => .fulfilled (.scalar (.flag false))

def Program.before : Program → List Job
  | .raised => [(.thenJob 1 .raise,.fulfilled receiver)]
  | .delivered n _ => [(.thenJob 1 (.deliver n),.fulfilled receiver)]
  | _ => []

def Program.history (p : Program) : List Job :=
  p.before ++ [(.resume,p.outcome),(.report,unitResult)]

def equality (x : Async.Value) := Check.same x x

def Program.expected : Program → List Check
  | .raised | .rejected => [equality reason,.truth (.scalar (.flag true))]
  | .inert _ => [equality receiver]
  | .delivered _ n | .product _ _ n => [equality (numeric n)]
  | .postfix _ y x => [equality (numeric y),equality (numeric x)]
  | .disjunction _ _ s => [equality (asText s)]

def settled (s : Async.State K) (i : Nat) : Option Async.Outcome :=
  match s.lookup i with
  | some (.settled r) => some r
  | _ => none

theorem settled_iff {s : Async.State K} :
    settled s i = some r ↔ s.lookup i = some (.settled r) := by
  unfold settled
  cases s.lookup i with
  | none => constructor <;> intro h <;> cases h
  | some q =>
    cases q with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

def Program.bounded : Program → Bool
  | .raised | .rejected | .disjunction .. => true
  | .inert n => decide (n ≤ 999999)
  | .delivered x y => decide (x ≤ 999999 ∧ y ≤ 999999)
  | .postfix x y z | .product x y z => decide (x ≤ 999999 ∧ y ≤ 999999 ∧ z ≤ 999999)

def accept (p : Program) (w : State) :=
  decide (p.bounded = true ∧ w.data.path = p.history ∧
    w.data.comparisons = p.expected ∧ w.data.localX = (prepare p).localX ∧
    w.data.reports = [[]] ∧ w.tasks.fresh = 3 ∧
    settled w.tasks 0 = some unitResult ∧
    settled w.tasks 1 = some p.outcome ∧
    settled w.tasks 2 = some unitResult)

def driver (p : Program) : Driver Tag Data := ⟨some (start p),next p,accept p⟩

def approved (p : Program) := (driver p).check p.history.length

theorem path_identity (xs : List Job) : xs.map (fun j => j) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

theorem path_of_execution (ok : Execution (driver p) s jobs t) : t.data.path = jobs := by
  have a := ok.post (fun _ => True) Data.path (fun j => j)
    (fun d ops h => by
      change some (start p) = some (d,ops) at h
      cases h
      exact ⟨trivial,rfl⟩)
    (fun fresh d j u ops h _ => by
      change next p fresh d j = some (u,ops) at h
      unfold next at h
      obtain ⟨⟨_,_⟩,_,h⟩ := bind_some h
      cases h
      exact ⟨trivial,rfl⟩)
  exact a.2.trans (path_identity _)

def Ended (p : Program) (s t : State) :=
  Execution (driver p) s p.history t ∧ p.bounded = true ∧
  s.data.path = [] ∧ t.data.comparisons = p.expected ∧ t.data.localX = (prepare p).localX ∧
  t.data.reports = [[]] ∧ t.tasks.fresh = 3 ∧
  t.tasks.lookup 0 = some (.settled unitResult) ∧
  t.tasks.lookup 1 = some (.settled p.outcome) ∧
  t.tasks.lookup 2 = some (.settled unitResult) ∧
  t.tasks.queue = [] ∧ t.tasks.unhandled = []

theorem approved_iff : approved p = true ↔ ∃ s t, Ended p s t := by
  constructor
  · intro ok
    obtain ⟨s,jobs,t,run⟩ := Deferred.Driver.checked ok
    obtain ⟨small,path,a,x,b,n,f,r,g⟩ := of_decide_eq_true run.accepted.1
    have steps := (path_of_execution run).symm.trans path
    subst jobs
    obtain ⟨ops,started⟩ := (Deferred.sent run.start).1
    have first : s.data.path = [] :=
      congrArg (fun u : Data × Ops => u.1.path) (Option.some.inj started).symm
    exact ⟨s,t,run,small,first,a,x,b,n,settled_iff.mp f,settled_iff.mp r,settled_iff.mp g,
      run.steps.empty,run.accepted.2⟩
  · rintro ⟨s,t,run,_⟩
    unfold approved Deferred.Driver.check
    rw [(run.replay _).mpr (Nat.le_refl _),Option.any_some]
    exact decide_eq_true run.accepted

theorem no_early_success (h : Ended p s t) {n : Nat} (short : n < p.history.length) :
    (driver p).run n = none := by
  cases test : (driver p).run n with
  | none => rfl
  | some u =>
    unfold Deferred.Driver.run at test
    rw [h.1.start] at test
    exact (Nat.not_le_of_gt short ((h.1.steps.budget n).mp ⟨u,test⟩)).elim

end JsProof.Test262.AwaitReaction
