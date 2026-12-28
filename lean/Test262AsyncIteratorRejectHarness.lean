import Test262AsyncFromSyncJobLaws
import Test262GeneratorMetaSyntax

/-!
Assertions shared by Array.fromAsync rejection profiles. This is
the native-promise case of asyncHelpers.js. There are separate jobs
for the res.then carrier, the constructor test, resolving an assertion
with that check, and (if present) the caller's await subscriber.
Unobserved assertions must also fulfill before the engine can pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Assertion

open AsyncFromSync (Machine Message)


inductive Constructor where
  | typeError | rangeError | error | testError
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The constructor projection preserves freshness among subjects.
    Only the async assertion observes errors, solely by their realm's
    constructor. The test's callback never receives an error object. -/
def Constructor.reason (addr : Nat) : Constructor → Async.Value
  | .typeError => .object (3 * addr)
  | .rangeError => .object (3 * addr + 1)
  | .error => .object (3 * addr + 2)
  | .testError => .testError addr

def Constructor.failure (addr : Nat) (c : Constructor) :=
  Async.Outcome.rejected (c.reason addr)

theorem ctor_eq {a b : Constructor} {i : Nat} (ok : a.failure i = b.failure i) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (solve | cases ok) | skip
  all_goals
    injection ok with eq
    injection eq with eq
    first
    | exact False.elim (Nat.succ_ne_self _ eq)
    | exact False.elim (Nat.succ_ne_self _ eq.symm)
    | exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) eq)
    | exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) eq.symm)
    | exact False.elim (Nat.succ_ne_self _ (Nat.succ.inj eq))
    | exact False.elim (Nat.succ_ne_self _ (Nat.succ.inj eq.symm))

theorem distinct {c : Constructor} {i j : Nat}
    (ok : c.reason i = c.reason j) : i = j := by
  cases c with
  | testError => injection ok
  | typeError =>
    injection ok with eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq
  | rangeError =>
    injection ok with eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.succ.inj eq)
  | error =>
    injection ok with eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.succ.inj (Nat.succ.inj eq))

inductive Placement where
  | inline | saved | detached
  deriving Repr, Lean.ToExpr

structure Case (α : Type) where
  subject : α
  expected : Constructor
  place : Placement := .inline
  deriving Repr, Lean.ToExpr

inductive Handler (α β : Type) where
  | step (k : β)
  | carrier (target : Nat)
  | observe (subject : Nat) (ctor : Constructor)
  | install
  | resolve (target : Nat)
  | after (remaining : List (Case α))
  | report

structure Extra (σ : Type) where
  state : σ
  approvals : List Constructor := []
  reports : List (List Async.Value) := []

abbrev World (α β σ : Type) := Machine (Handler α β) (Extra σ)

structure Model (α β σ : Type) where
  initial : σ
  launch : World α β σ → Nat → α → Option (World α β σ)
  step : World α β σ → Nat → Nat → β → Async.Outcome → Option (World α β σ)
  after : World α β σ → Option (World α β σ) := some

def unit := Async.Outcome.fulfilled (.scalar .undef)

variable {α β σ : Type}

def allocate (s : World α β σ) : Nat × World α β σ :=
  (s.tasks.fresh,{s with tasks:=s.tasks.alloc})

def waitOn (s : World α β σ) (src dst : Nat) (k : Handler α β) :
    Option (World α β σ) := do
  let tasks ← s.tasks.subscribe src (.client src dst k)
  return {s with tasks}

def attach (s : World α β σ) (src : Nat) (k : Handler α β) : Option (World α β σ) := do
  let (_,t) ← s.link src k
  return t

def establish (s : World α β σ) (src dst : Nat) : World α β σ :=
  {s with tasks:={s.tasks with queue:=s.tasks.queue ++ [(.client src dst .install,unit)]}}

def transfer (s : World α β σ) (dst target : Nat) (out : Async.Outcome) :
    Option (World α β σ) := do
  let t ← s.settle target out
  t.settle dst unit

def identifies (subject : Nat) (out : Async.Outcome) (ctor : Constructor) : Bool :=
  match out,ctor with
  | .rejected (.testError _),.testError => true
  | _,_ => decide (out = ctor.failure subject)

def inspect (s : World α β σ) (dst subject : Nat) (ctor : Constructor)
    (out : Async.Outcome) : Option (World α β σ) := do
  guard (identifies subject out ctor)
  let t := {s with extra:={s.extra with approvals:=s.extra.approvals ++ [ctor]}}
  t.settle dst unit

/-- An inline assertion allocates its own capability before calling
    the arrow. A saved subject is launched outside the arrow. -/
def runCase (model : Model α β σ) (s : World α β σ) (c : Case α) :
    Option (Nat × Nat × World α β σ) := do
  let (a,t) := allocate s
  match c.place with
  | .inline =>
    let (b,t) := allocate t
    return (a,b,← model.launch t b c.subject)
  | _ =>
    let u ← model.launch t a c.subject
    let (b,u) := allocate u
    return (b,a,u)

def drive (model : Model α β σ) (s : World α β σ) (main : Nat) :
    List (Case α) → Option (World α β σ)
  | [] => s.settle main unit
  | c :: cs => do
    let (assertion,subject,t) ← runCase model s c
    let (carrier,t) := allocate t
    let t ← attach t subject (.carrier carrier)
    let (checked,t) ← t.link carrier (.observe subject c.expected)
    let t := establish t checked assertion
    match c.place with
    | .detached =>
      guard cs.isEmpty
      t.settle main unit
    | _ => waitOn t assertion main (.after cs)

def handle (model : Model α β σ) : AsyncFromSync.Client (Handler α β) (Extra σ) :=
    fun s src dst msg out => do
  match msg with
  | .step k => model.step s src dst k out
  | .carrier target | .resolve target => transfer s dst target out
  | .observe subject ctor => inspect s dst subject ctor out
  | .install =>
    guard (out = unit)
    attach s src (.resolve dst)
  | .after cs =>
    guard (out = unit)
    drive model (← model.after s) dst cs
  | .report =>
    guard (out = unit)
    let t := {s with extra:={s.extra with reports:=s.extra.reports ++ [[]]}}
    t.settle dst unit

def start (model : Model α β σ) (cs : List (Case α)) : Option (World α β σ) := do
  let (main,t) := allocate {extra:={state:=model.initial}}
  let u ← drive model t main cs
  attach u main .report

end Assertion
end JsProof.Test262.AsyncIteratorReject
