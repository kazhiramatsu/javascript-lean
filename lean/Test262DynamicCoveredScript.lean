import Test262DynamicCoveredHeap
import Test262Assert

/-!
The selected syntax evaluates a parenthesized comma expression before
the constructor test. A callback's caught TypeError and the asynchronous
fate of the import promise occupy separate completion channels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCovered
open DynamicActive (Batch submit capability dispatched)
open DynamicActive.Intrinsic (realm ascii)
open Values (Text)

structure Context where
  heap : Store := realm
  sent : Batch := {}
  deriving Repr

inductive Atom where
  | request
  | function
  deriving DecidableEq, Repr

/-- Nonempty comma expression. All leaves already evaluate to values. -/
inductive Chain where
  | last (value : Atom)
  | before (discard : Atom) (rest : Chain)
  deriving DecidableEq, Repr

def emit (s : Context) : Context := {s with sent := (submit (.literal []) s.sent).2}
def make (s : Context) : Context := {s with heap := (create s.heap).2}

def atom (s : Context) : Atom → Option (Candidate × Context)
  | .request => do
    let (id,t) ← capability (.literal []) ⟨false,false⟩ s.sent
    pure (.promise id,{s with sent := t})
  | .function => some (.ordinary (create s.heap).1,make s)

def eval (s : Context) : Chain → Option (Candidate × Context)
  | .last a => atom s a
  | .before a rest => do
    let (_,t) ← atom s a
    eval t rest

def next (s : Context) : Atom → Context
  | .request => emit s
  | .function => make s

def candidate (s : Context) : Atom → Candidate
  | .request => .promise s.sent.tasks.fresh
  | .function => .ordinary (create s.heap).1

theorem effect (s : Context) (a : Atom) : atom s a = some (candidate s a,next s a) := by
  cases a with
  | request => rw [atom,dispatched]; rfl
  | function => rfl

/-- Executing a prefix preserves every effect even when the value is
    discarded by the comma operator. Only the rightmost value is tested. -/
def Chain.split (s : Context) : Chain → Context × Atom
  | .last x => (s,x)
  | .before a e => e.split (next s a)

theorem evaluates (s : Context) (e : Chain) :
    eval s e = some (candidate (e.split s).1 (e.split s).2,next (e.split s).1 (e.split s).2) := by
  induction e generalizing s with
  | last a => exact effect s a
  | before a e ih =>
    rw [eval,effect]
    exact ih (next s a)

abbrev Answer := Objects.Completion Objects.Value × Context

def evaluateNew (s : Context) (e : Chain) : Option Answer := do
  let (v,t) ← eval s e
  let (result,h) ← construct t.heap v
  return (result,{t with heap := h})

theorem refused {s prior : Context} {e : Chain} (last : e.split s = (prior,.request)) :
    evaluateNew s e = some (.typeError,emit prior) := by
  rw [evaluateNew,evaluates,last]
  rfl

def created (s : Context) : Context := {s with heap := (allocateInstance s.heap).2}

theorem allowed {s prior : Context} {e : Chain} (last : e.split s = (prior,.function)) :
    evaluateNew s e = some (.normal (.object (allocateInstance prior.heap).1),created prior) ∧
    Constructed prior.heap (allocateInstance prior.heap).1 (created prior).heap := by
  refine ⟨?_,instance_created _⟩
  rw [evaluateNew,evaluates,last]
  change (construct (create prior.heap).2 (.ordinary (create prior.heap).1) >>= _) = _
  rw [(instance_created _).ran]
  rfl

inductive Probe where
  | throws (e : Chain)
  | typeOf (e : Chain) (name : Text)
  deriving Repr, DecidableEq

inductive Observation where
  | caughtTypeError
  | equal (observed expected : Text)
  deriving Repr, DecidableEq

/-- Neither helper observes the returned import promise. A harness mismatch
    cannot be used to discharge an expected TypeError. -/
def assertion (s : Context) : Probe → Option (Observation × Context)
  | .throws e => do
    let (.typeError,t) ← evaluateNew s e | none
    return (.caughtTypeError,t)
  | .typeOf e expected => do
    let (.normal (.object _),t) ← evaluateNew s e | none
    let actual := ascii "object"
    guard (Harness.same (.text actual) (.text expected))
    return (.equal actual expected,t)

def execute (s : Context) : List Probe → Option (List Observation × Context)
  | [] => some ([],s)
  | p :: ps => do
    let (seen,t) ← assertion s p
    let (rest,u) ← execute t ps
    pure (seen :: rest,u)

def direct := Chain.last .request
def rightImport := Chain.before .function (.last .request)
def leftImport := Chain.before .request (.last .function)

def expected : List Probe :=
  [.throws direct,.throws rightImport,.typeOf leftImport (ascii "object")]

def checks : List Observation :=
  [.caughtTypeError,.caughtTypeError,.equal (ascii "object") (ascii "object")]

def one := emit ({} : Context)
def two := emit (make one)
def three := emit two
def final := created three

structure Traced : Prop where
  first : evaluateNew {} direct = some (.typeError,one)
  second : evaluateNew one rightImport = some (.typeError,two)
  third : evaluateNew two leftImport = some (.normal (.object (allocateInstance three.heap).1),final)
  discarded : two.heap = (create one.heap).2
  shape : Constructed three.heap (allocateInstance three.heap).1 final.heap
  retained : final.sent = three.sent
  allChecks : execute {} expected = some (checks,final)

theorem traced : Traced := by
  have finalStep := allowed (s := two) (e := leftImport) (prior := three) rfl
  exact ⟨refused rfl,refused rfl,finalStep.1,rfl,finalStep.2,rfl,rfl⟩

end JsProof.Test262.DynamicCovered
