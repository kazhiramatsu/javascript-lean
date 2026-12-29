import Test262AnnexBarrierLayer
import ObjectForInExact
import Test262ForOfArraySteps
import Test262Reflexivity

/-!
Enclosing runtime contexts. A one-key ordinary for-in enumerates only key, a one-element Array iterator yields its number and then finishes, and destructuring an empty caught object performs a missing-property Get. A bare catch parameter receives the thrown null directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
open ScopeEval (allowed)
open AnnexProperty (permit)

inductive Scope where
  | block (n : Nat)
  | switched
  | counted
  | keyLoop (v : Nat)
  | valueLoop (v : Nat)
  | pattern
  | simple
  deriving Lean.ToExpr

def Scope.path : Scope → List Layer
  | .block _ => [.block .f]
  | .switched => [.cases .f]
  | .counted | .keyLoop _ | .valueLoop _ => [.iteration .f]
  | .pattern => [.destructuredCatch .f]
  | .simple => [.namedCatch .f]

def Scope.bound : Scope → V
  | .block n | .valueLoop n => num n
  | .switched | .counted | .pattern => .undef
  | .keyLoop _ => str "key"
  | .simple => .primitive .null

theorem eligible_main (s : Scope) : Eligible s.path .f ↔ s = .simple := by
  rw [← eligible_iff]
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

theorem alternate (s : Scope) : Eligible s.path .alternate := by
  apply eligible_iff.mp
  cases s <;> rfl

theorem alternate_iff {scope : Scope} : Name.alternate ∈ names scope.path form ↔
    Name.alternate ∈ form.declarations :=
  ⟨fun h => (names_iff.mp h).1,fun h => names_iff.mpr ⟨h,alternate _⟩⟩

def receiver (n : Nat) : Objects.Heap Unit :=
  ⟨[{prototype:=some 1,properties:=[(key "key",.fresh (num n))]},{}],()⟩

def emptyObject : Objects.Heap Unit := ⟨[{prototype:=some 1},{}],()⟩

def array (v : Nat) := Objects.Arrays.build (some 1) 1 [some (num v)]

def Enumerates (v : Nat) :=
  Objects.ForIn.Walk Objects.ForIn.still (receiver v) (Objects.ForIn.start 0)
    [ascii "key"] (receiver v)

theorem enumerates (v : Nat) : Enumerates v :=
  Objects.ForIn.sound (fuel:=8) (by rfl)

def Pulls (v : Nat) :=
  ForOf.Sparse.Literal [some (num v)] (array v) ∧
  ForOf.Sparse.Pull .direct (array v) 0 (.value (num v),ForOf.Sparse.realm (array v)) ∧
  ForOf.Sparse.Pull .direct (array v) 1 (.done,ForOf.Sparse.realm (array v))

theorem pulls (v : Nat) : Pulls v :=
  ⟨rfl,ForOf.Sparse.step_iff.mp rfl,ForOf.Sparse.step_iff.mp rfl⟩

theorem catch_missing (call : Objects.Calls Unit) :
    Objects.Get call emptyObject 0 (key "f") (.object 0) 2 (.normal .undef,emptyObject) :=
  ⟨none,.parent (show emptyObject.node 0 = some {prototype:=some 1} by rfl) rfl rfl
    (.missing (show emptyObject.node 1 = some {} by rfl) rfl rfl),.absent⟩

inductive Control where
  | normal | breakLoop

/-- Each enclosing body executes once. A classic for consumes break.
The single-key and single-element traversals reach normal exhaustion. -/
inductive Surrounds : Scope → V → Control → Prop
  | block : Surrounds (.block n) (num n) .normal
  | switched : Surrounds .switched .undef .normal
  | counted : Surrounds .counted .undef .breakLoop
  | keyLoop : Enumerates n → Surrounds (.keyLoop n) (str "key") .normal
  | valueLoop : Pulls n → Surrounds (.valueLoop n) (num n) .normal
  | pattern : (∀ call, Objects.Get call emptyObject 0 (key "f") (.object 0) 2
      (.normal .undef,emptyObject)) → Surrounds .pattern .undef .normal
  | simple : Surrounds .simple (.primitive .null) .normal

def Scope.control : Scope → Control
  | .counted => .breakLoop
  | _ => .normal

theorem surrounds (scope : Scope) : Surrounds scope scope.bound scope.control := by
  cases scope with
  | block => exact .block
  | switched => exact .switched
  | counted => exact .counted
  | keyLoop => exact .keyLoop (enumerates _)
  | valueLoop => exact .valueLoop (pulls _)
  | pattern => exact .pattern catch_missing
  | simple => exact .simple

theorem Surrounds.unique (a : Surrounds s x c) : x = s.bound ∧ c = s.control := by
  cases a <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AnnexBarrier
