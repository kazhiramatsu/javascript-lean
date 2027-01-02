import FlowAnnexIterationPull
import FlowSparseArrayLiteral
import FlowLinearGuard
import Test262ForOfArrayWalk

/-!
The right-hand side is an independent Get on the array, executed after
the iterator pull. Keys bypass Get. Entries inspect both pair fields and
the length descriptor, preserving the three individual observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArrayComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf.Sparse (Slots Atom Method Store Compared Inspected realm calls receiver number Log Walk)
open Objects.Assign (indexKey lengthKey)
open AnnexIteration (pull pull_iff)
variable {xs : Slots} {o : Objects.Object} {m : Method} {i n : Nat} {r : ForOf.Sparse.Result}
  {lines : Log} {line : List Compared} {s t : Store}

def source (i : Nat) : Code Store Atom :=
  (AnnexIteration.read calls 0 (indexKey i) receiver 3).bind fun
    | .normal v => .done v
    | _ => .blocked "comparison read threw"

theorem source_of_read {v : Atom} (got : ForOf.Sparse.Read o i (.normal v,realm o)) :
    Trace (source i) (realm o) v (realm o) :=
  bind_iff.mpr ⟨.normal v,_,AnnexIteration.read_iff.mpr got,done_iff.mpr ⟨rfl,rfl⟩⟩

def direct (i : Nat) (v : Atom) : Code Store (List Compared) :=
  (source i).bind fun rhs =>
    require (v = rhs) (.done [⟨.element,v,rhs⟩])

theorem direct_ok {v : Atom} (got : ForOf.Sparse.Read o i (.normal v,realm o)) :
    Trace (direct i v) (realm o) [ForOf.Sparse.equal .element v] (realm o) :=
  bind_iff.mpr ⟨v,_,source_of_read got,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,.done⟩)⟩

def entry (i : Nat) (pair : Objects.Object) : Code Store (List Compared) :=
  require (pair.own (indexKey 0) = some (.fresh (number i))) <|
    match pair.own (indexKey 1) with
    | some (.data left true true true) =>
      (source i).bind fun right =>
        require (left = right) <|
        require (pair.own lengthKey = some (Objects.Arrays.lengthDesc 2 true)) <|
          .done [ForOf.Sparse.equal .key (number i),⟨.entry,left,right⟩,
            ForOf.Sparse.equal .size (number 2)]
    | _ => .blocked "missing entry field"

def inspect (i : Nat) : Method → ForOf.Sparse.Result → Code Store (List Compared)
  | .direct,.value v | .iterator,.value v => direct i v
  | .keys,.value v => require (v = number i) (.done [⟨.element,v,number i⟩])
  | .entries,.entry pair => entry i pair
  | _,_ => .blocked "unexpected iterator result"

theorem inspected (ok : Inspected o i m r line) :
    Trace (inspect i m r) (realm o) line (realm o) := by
  cases ok with
  | direct got | iterator got => exact direct_ok got
  | key => exact Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,.done⟩)
  | entry field0 field1 got size =>
    apply Flow.VM.execution_iff.mpr
    rw [inspect,entry,require_iff,field1]
    exact ⟨field0,Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (source_of_read got),
      require_iff.mpr ⟨rfl,require_iff.mpr ⟨size,.done⟩⟩⟩⟩

end JsProof.Test262.ForOfArrayComposition
