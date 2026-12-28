import Test262ClassicForCountRun
import Test262ForOfArraySteps
import Test262ForOfScopeLoops

/-!
Binding initialization consumes one array element and requests iterator cleanup. An unlabelled break in the statement carries the preceding assignment's value. Outside the loop x is unresolvable and typeof x is the string undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCount
open ClassicForCells (Cell)
open ClassicFor (Execution Loop Final skip always early)
open ForOf (Exit Scalar Cleanup)
open ForOf.Lexical (Answer Atom num undefinedText)
open ForOf.Sparse (Pull Literal realm)

def one (v : Atom) : Objects.Object := Objects.Arrays.build (some 1) 1 [some v]

theorem pull (v : Atom) : Literal [some v] (one v) ∧
    Pull .direct (one v) 0 (.value v,realm (one v)) := by
  have existsOne : Literal [some v] (one v) := rfl
  have inside : 0 < [some v].length := Nat.zero_lt_succ _
  exact ⟨existsOne,(ForOf.Sparse.literal_step existsOne inside (by change 1 ≤ _;decide)
    .direct).1⟩

/-- Under pristine array iterator intrinsics there is no return method.
Count lookups separately from calls. A one-element binding pattern
has not observed done, even for a single-element array. -/
def cleanup : Cleanup (Nat × Nat) :=
  ⟨fun s => (.absent,(s.1+1,s.2)),fun s => (.object,(s.1,s.2+1))⟩

theorem close (p : Exit) (lookups calls : Nat) :
    cleanup.close p (lookups,calls) = (p,(lookups+1,calls)) := rfl

structure Current where
  cell : Cell
  assigned : Scalar

def outer (v : Nat) : Current := ⟨.start none false (num v),.undef⟩

def singleLoop (v : Nat) : Loop Current :=
  ⟨skip,fun s => (.ok (),{s with cell := s.cell.copy}),always,
   fun s => ((ForOf.Exit.stop none none).fill (some (.num v)),{s with assigned := .num v}),skip⟩

def singleEnd (v : Nat) : Final Current :=
  ⟨.body,.stop none (some (.num v)),⟨(outer v).cell.copy,.num v⟩⟩

def observed (v : Nat) := [Answer.normal undefinedText,Answer.normal (num v)]

structure Bound (v : Nat) : Prop where
  literal : Literal [some (num v)] (one (num v))
  first : Pull .direct (one (num v)) 0 (.value (num v),realm (one (num v)))
  closeOnce : cleanup.close (.normal none) (0,0) = (.normal none,(1,0))
  ran : Execution (singleLoop v) [] 1 (outer v) (singleEnd v)
  localRead : (singleEnd v).state.cell.capture.invoke (singleEnd v).state.cell.memory =
    some (.normal (num v))
  carries : (singleEnd v).exit.finish = .normal (some (.num v))
  assigned : (singleEnd v).state.assigned = .num v
  restored : (singleEnd v).state.cell.leave = some .referenceError
  checks : ForOf.Lexical.destructured (num v) = some (observed v)

theorem bound_one (v : Nat) : Bound v :=
  ⟨(pull _).1,(pull _).2,close _ _ _,
    early (e := .stop none (some (.num v))) (.ready rfl rfl) rfl rfl rfl rfl,
    rfl,rfl,rfl,rfl,ForOf.Lexical.restored _⟩

end JsProof.Test262.ClassicForCount
