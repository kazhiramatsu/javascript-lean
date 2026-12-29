import Test262ModuleClientRead

/-!
The two helper clients differ at the initial lookup of $DONE, before
any user callback can run. A returned promise keeps the original reason
on rejection, but its fulfillment value never reaches $DONE.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleClient
open Values ModuleImportReaction

namespace Helper

inductive Return where
  | throws (reason : Async.Value)
  | promise (outcome : Async.Outcome)
  | nonThenable
  deriving Repr, DecidableEq

inductive Trace where
  | testError
  | misuse
  | typeError
  | reportSync (v : Async.Value)
  | reaction (outcome : Async.Outcome) (args : List Async.Value)
  deriving Repr, DecidableEq

def forward : Async.Outcome → List Async.Value
  | .fulfilled _ => []
  | .rejected reason => [reason]

def run {S : Type} (hasDone : Bool) (callback : Option (S → Return × S)) (s : S) :
    Trace × S := Id.run do
  if !hasDone then return (.testError,s)
  let some invoke := callback | return (.misuse,s)
  let (result,t) := invoke s
  match result with
  | .throws v => return (.reportSync v,t)
  | .nonThenable => return (.typeError,t)
  | .promise r => return (.reaction r (forward r),t)

theorem bypass {S : Type} (callback : Option (S → Return × S)) (s : S) :
    run false callback s = (.testError,s) := rfl

theorem promise {S : Type} {callback : S → Return × S} {s t r}
    (called : callback s = (.promise r,t)) (supported : r.supported = true) :
    run true (some callback) s = (.reaction r (forward r),t) ∧
    Waits r true false := by
  refine ⟨?_,waits supported true false⟩
  simp only [run,called]
  rfl

theorem success {S : Type} {callback : S → Return × S} {s t v}
    (called : callback s = (.promise (.fulfilled (.scalar v)),t)) :
    run true (some callback) s = (.reaction (.fulfilled (.scalar v)) [],t) ∧
    Waits (.fulfilled (.scalar v)) true false := promise called rfl

theorem rejected {S : Type} {callback : S → Return × S} {s t reason}
    (called : callback s = (.promise (.rejected reason),t)) :
    run true (some callback) s = (.reaction (.rejected reason) [reason],t) ∧
    Waits (.rejected reason) true false := promise called rfl

def empty (calls : Nat) : Return × Nat := (.promise normal,calls+1)
def poison (calls : Nat) : Return × Nat := (.throws (.object 0),calls+1)

-- The harness allocates an ordinary Test262Error. Check the inherited
-- constructor used by assert.throws in the same realm.
def testHeap : Objects.Heap Unit := ⟨[{}, {},
  {prototype := some 0,properties := [GeneratorMeta.hidden "constructor" (.object 1) true]}],()⟩

def failed := testHeap.allocate {prototype := some 2,properties := [
  GeneratorMeta.hidden "message" (GeneratorMeta.str "asyncTest called without async flag") true]}

theorem caught (call : Objects.Calls Unit) :
    Objects.Get call failed.2 failed.1 (GeneratorMeta.key "constructor")
      (.object failed.1) 2 (.normal (.object 1),failed.2) := Objects.get_iff.mpr rfl

end Helper

-- An empty try completes normally. This derivation holds for every
-- binding action, including one that would suspend or fail if run.
def Skipped (cs : List Clause) :=
  ∀ (S : Type) (handler : Clause → TryFlow.Handler S Values.Datum) (s : S),
    ∀ c ∈ cs, TryFlow.Execution .undef TryFlow.empty (some (handler c)) none s
      (.normal (some .undef),s)

theorem skipped (cs : List Clause) : Skipped cs := by
  intro S handler s c _
  exact TryFlow.run_iff.mp rfl

def execute {S : Type} (k : Clause → TryFlow.Handler S Values.Datum) :
    List Clause → S → Option S
  | [],s => some s
  | c :: cs,s => do
    let (.normal (some .undef),t) ← TryFlow.run .undef TryFlow.empty (some (k c)) none s | none
    execute k cs t

theorem untouched {S : Type} (k : Clause → TryFlow.Handler S Values.Datum)
    (cs : List Clause) (s : S) : execute k cs s = some s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [execute]
    exact ih

namespace Decl
open GeneratorMeta (World key Chain)
open AsyncFactory (initial allocate base ctor)

def named (x : String) := allocate (initial .plain) base x 0
def literal (x : String) := allocate (named x).2 base "" 0
def state (x : String) := (literal x).2

structure Brand (x : String) : Prop where
  fresh : (named x).1 ≠ (literal x).1
  callable : ((state x).role (named x).1).callable = true
  ordinary : ((state x).role (named x).1).constructible = false
  constructorGet : ∀ call : Objects.Calls Unit,
    Objects.Get call (state x).heap (literal x).1 (key "constructor") (.object (literal x).1) 12
      (.normal (.object ctor),(state x).heap)
  prototypeGet : ∀ call : Objects.Calls Unit,
    Objects.Get call (state x).heap ctor (key "prototype") (.object ctor) 12
      (.normal (.object base),(state x).heap)
  ancestry : Chain (state x).heap base (named x).1 12 true
  instanceOf : (state x).instanceTest (.object (named x).1) ctor = some true

theorem brand (x : String) : Brand x := by
  refine ⟨?_,rfl,rfl,?_,?_,GeneratorMeta.ancestor_iff.mp rfl,rfl⟩
  · change 6 ≠ 7
    decide
  · exact GeneratorMeta.data_get (h := state x) rfl
  · exact GeneratorMeta.data_get (h := state x) rfl

def result (s : Text) := Async.Outcome.fulfilled (.scalar (.text s))

structure Observed (name : String) (text expected : Text) : Prop where
  intrinsic : Brand name
  ready : Waits (result text) true false
  compared : Harness.same (.text expected) (.text text) = true
  same : expected = text

theorem observed (x : String) {t e} (ok : Harness.same (.text e) (.text t) = true) :
    Observed x t e := by
  have eq := (Harness.same_iff _ _).mp ok
  exact ⟨brand x,waits rfl _ _,ok,by cases eq; rfl⟩

end Decl
end JsProof.Test262.ModuleClient
