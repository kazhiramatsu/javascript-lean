import Test262ForInEvalScope
import Test262ForInEvalSearch
import Test262ForInOrderSetup

/-!
The inner program constructs an array, including its prototype's
nonenumerable length, or an ordinary object with four integer keys.
Visit order is computed by the ordinary object model. The outside
checks run after evaluating the nested Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (Atom num)
open ForInReturn (Trace Body Outcome)
open Objects.ForIn (start)

inductive Literal where
  | array (a b c d : Nat)
  | object (a b c d : Text)
  deriving Lean.ToExpr

def Literal.join : Literal → Join
  | .array .. => .short
  | .object .. => .bitAnd

def Literal.heap : Literal → Option (Heap State)
  | .array a b c d => do
    let array ← Objects.Arrays.literal (some 1)
      [some (num a),some (num b),some (num c),some (num d)]
    pure ⟨[array,Objects.Arrays.build (some 2) 0 [],{}],{}⟩
  | .object a b c d =>
    let obj := ForInOrder.literal {prototype := some 1}
      [(ascii "2",ForInScope.text a),(ascii "1",ForInScope.text b),
       (ascii "4",ForInScope.text c),(ascii "3",ForInScope.text d)]
    some ⟨[obj,{}],{}⟩

structure Program where
  declares : Bool
  rhs : Literal
  queries : List Text
  deriving Lean.ToExpr

def Program.run (p : Program) : Option (Outcome State) := do
  let h ← p.rhs.heap
  ForInReturn.run (visit 0 false) [] 12 .undef h (start 0)

def TimeBound (p : Program) (r : Outcome State) :=
  ∃ h n, p.rhs.heap = some h ∧ n ≤ 12 ∧
    Trace (visit 0 false) [] n .undef h (start 0) r

theorem run_iff {p : Program} {r} : p.run = some r ↔ TimeBound p r := by
  constructor
  · intro ok
    obtain ⟨h,init,ok⟩ := Objects.ForIn.unpack ok
    obtain ⟨n,le,steps⟩ := ForInReturn.run_iff.mp ok
    exact ⟨h,n,init,le,steps⟩
  · rintro ⟨h,n,init,le,steps⟩
    rw [Program.run,init]
    exact ForInReturn.run_iff.mpr ⟨n,le,steps⟩

/-- The array case first compares the accumulator and loop value.
The object case first scans the eval result, then checks equality. -/
def valid (p : Program) (r : Outcome State) : Bool :=
  match r.exit with
  | .normal (some (.text value)) =>
    let acc := r.heap.extra.output
    let equal := decide (acc = value)
    match p.rhs.join with
    | .short => equal && (series .short acc p.queries).1
    | .bitAnd => (series .bitAnd value p.queries).1 && equal
  | _ => false

def check (p : Program) := p.run.any fun r => !r.keys.isEmpty && valid p r

theorem valid_iff {p : Program} {r : Outcome State}
    (value : r.exit = .normal (some (.text r.heap.extra.output))) :
    valid p r = true ↔ ∀ q ∈ p.queries, ∃ i, Objects.Strings.Occurrence.At r.heap.extra.output q i := by
  rw [valid,value]
  cases j : p.rhs.join <;> dsimp only <;>
    rw [Bool.and_eq_true,decide_eq_true_eq,success]
  · exact ⟨And.right,fun h => ⟨rfl,h⟩⟩
  · exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

end JsProof.Test262.ForInEval
