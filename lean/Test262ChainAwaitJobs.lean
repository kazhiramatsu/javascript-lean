import Test262ChainAwaitExpression

/-!
Native FIFO reactions for async helpers and return await. The helper result promise is 0 and its handler capability is 2. This-call instead uses input 0, return 1, observing handler 2 and last handler 3. Rejected results reach the error handler even if the rejection value is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open AsyncEdge (Op World Driver Execution Transition)

structure Probe where
  site : Site
  expected : Datum
  deriving Lean.ToExpr

structure Skipped where
  nested : Bool
  reason : Text
  expected : Datum
  deriving Lean.ToExpr

structure Checks where
  first : Probe
  rest : List Probe
  ending : Option Skipped
  hasFn : Bool
  deriving Lean.ToExpr

inductive Program where
  | helper (body : Checks)
  | receiver (value : Nat) (expected : Datum)
  deriving Lean.ToExpr

inductive Tag where
  | resume (k : Continue) (expected : Datum) (rest : List Probe) (ending : Option Skipped)
  | leave
  | verify (expected : Datum)
  | report (plain : Bool)

inductive Phase where
  | resume | leave | verify | report
  deriving DecidableEq

def mark : Async.Job Tag → Phase
  | (.resume ..,_) => .resume
  | (.leave,_) => .leave
  | (.verify ..,_) => .verify
  | (.report ..,_) => .report

structure Data where
  heap : Store
  answers : List (Datum × Datum) := []
  reports : List (List Async.Value) := []
  failed : Bool := false
  path : List Phase := []

abbrev State := World Tag Data
abbrev Task := Option (Data × List (AsyncEdge.Op Tag))

/-- The ordinary values and objects that may be wrapped by PromiseResolve
are checked by encode. For explicit Promise.resolve the Await operation
subscribes to that very promise, with no second resolution step. -/
def block (i : Nat) (d : Data) (a : Probe) (rest : List Probe) (ending : Option Skipped) :
    Task := do
  let (k,v,t) ← beginExpr d.heap a.site
  let token ← encode t v
  pure ({d with heap := t},
    [.alloc,.settle i (.fulfilled token),.on i (.resume k a.expected rest ending)])

def start : Program → Task
  | .helper p => do
    let (d,actions) ← block 1 {heap := initial p.hasFn} p.first p.rest p.ending
    pure (d,.alloc :: (actions ++ [.alloc,.on 0 (.report false)]))
  | .receiver x expected => do
    let (r,_) := fromThis (.object native.1)
    let (.normal v,h) ← r | none
    guard (v = .object native.1)
    pure ({heap := h},[.alloc,.settle 0 (.fulfilled (.scalar (.number (.ofNat x)))),
      .alloc,.on 0 .leave,.alloc,.on 1 (.verify expected),.alloc,.on 2 (.report true)])

def mismatch := Async.Outcome.rejected (.testError 0)

def note (d : Data) (lhs rhs : Datum) : Data :=
  {d with answers := d.answers ++ [(lhs,rhs)]}

def close (d : Data) : Option Skipped → Task
  | none => some (d,[.settle 0 Async.unitResult])
  | some e => do
    let (.normal (.primitive lhs),t) ← dead d.heap e.nested e.reason (fun _ _ => none) | none
    pure (note {d with heap := t} lhs e.expected,
      [.settle 0 (if Harness.same lhs e.expected then Async.unitResult else mismatch)])

def advance (fresh : Nat) (d : Data) (k : Continue) (expected : Datum)
    (rest : List Probe) (ending : Option Skipped) (v : Async.Value) : Task := do
  let (lhs,h) ← finishExpr d.heap k (← decode v)
  let next := note {d with heap := h} lhs expected
  if Harness.same lhs expected then
    match rest with
    | [] => close next ending
    | a :: more => block fresh next a more ending
  else pure (next,[.settle 0 mismatch])

def reported (plain : Bool) : Async.Outcome → List Async.Value
  | .fulfilled v => if plain then [v] else []
  | .rejected e => [e]

def react (fresh : Nat) (d : Data) : Async.Job Tag → Task
  | (.resume k expected rest ending,.fulfilled v) => advance fresh d k expected rest ending v
  | (.resume ..,.rejected e) => some (d,[.settle 0 (.rejected e)])
  | (.leave,r) => some (d,[.settle 1 r])
  | (.verify lhs,.fulfilled (.scalar rhs)) =>
    some (note d lhs rhs,[.settle 2 (if Harness.same lhs rhs then Async.unitResult else mismatch)])
  | (.verify ..,.fulfilled _) => none
  | (.verify ..,.rejected e) => some (d,[.settle 2 (.rejected e)])
  | (.report plain,r) =>
    some ({d with reports := d.reports ++ [reported plain r],failed := d.failed || r.isRejection},
      [.settle (if plain then 3 else 2) Async.unitResult])

def Program.expected : Program → List Datum
  | .helper b =>
    (b.first :: b.rest).map Probe.expected ++ b.ending.toList.map Skipped.expected
  | .receiver _ expected => [expected]

def Program.phases : Program → List Phase
  | .helper b => ((b.first :: b.rest).map fun _ => .resume) ++ [.report]
  | .receiver .. => [.leave,.verify,.report]

def Program.doneArgs : Program → List Async.Value
  | .helper _ => []
  | .receiver .. => [Async.undef]

def Program.calls : Program → Nat
  | .helper b => if b.hasFn then 1 else 0
  | .receiver .. => 0

def Program.post (p : Program) (d : Data) : Prop :=
  d.failed = false ∧ d.reports = [p.doneArgs] ∧ d.path = p.phases ∧
    d.answers = p.expected.map (fun v => (v,v)) ∧ d.heap.extra.calls.length = p.calls

instance (p : Program) (d : Data) : Decidable (p.post d) := by
  unfold Program.post
  infer_instance

def driver (p : Program) : Driver Tag Data where
  start := (start p).map (fun (d,xs) => ({d with path := []},xs))
  next fresh d j := (react fresh d j).map (fun (u,xs) => ({u with path := d.path ++ [mark j]},xs))
  accept d := decide (p.post d)

def check (p : Program) := (driver p).check p.phases.length

end JsProof.Test262.ChainAwait
