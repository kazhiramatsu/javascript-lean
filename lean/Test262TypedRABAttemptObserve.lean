import Test262TypedRABAttemptCodec

/-!
The marker used by an argument assertion belongs to finalElement or a
fold binding. The result can use a distinct finalResult binding. Compute
its value from the branch actually taken and the harness classifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)
open IteratorAttempt (tracking freshBlock Clear Physical phase indexArg)
open IteratorResizeCallback (concrete)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayIndex (converted exactCell Filled)
open TypedSpeciesDefault (fresh fresh_length)
open IteratorAttempt (values columns columns_iff scalarResult Recorded)
abbrev Environment := IteratorAttempt.Assignments

def resultEnv (other shrunk float : Bool) (env : Environment) :=
  if other then {env with marker:=some (undefinedValue (shrunk && float))} else env

def checkResult (q : Frame) (env : Environment) (xs : List Datum) (v : V)
    (float : Bool) : Check → Bool
  | .list vec =>
    decide ((q.method = .filter ∨ q.method = .map) ∧ v = .object q.before.nodes.length ∧
      values env vec = some (xs.map fun d => .primitive (stored float d)))
  | test => decide (scalarResult env test = some v)

def Confirmed (q : Frame) (env : Environment) (xs : List Datum) (v : V)
    (float : Bool) : Check → Prop
  | .list vec =>
    (q.method = .filter ∨ q.method = .map) ∧ v = .object q.before.nodes.length ∧
      values env vec = some (xs.map fun d => .primitive (stored float d))
  | test => scalarResult env test = some v

theorem check_result_iff {q env xs v float test} :
    checkResult q env xs v float test = true ↔ Confirmed q env xs v float test := by
  cases test <;> rw [checkResult,Confirmed,decide_eq_true_eq] <;> intro _ eq <;> cases eq

def satisfied (q : Frame) (other shrunk : Bool) (env : Environment) (z : Trail State) : Bool :=
  let out := z.heap.extra.output.reverse
  let check := q.call.assertions
  match z.result with
  | .normal v =>
    let result (f : Bool) := checkResult q (resultEnv other shrunk f env) out v f check.result
    decide (0 < z.heap.extra.indices.length ∧ z.heap.extra.indices.length = q.size ∧
      z.events.length = q.size ∧ (q.method = .map → out.length = q.size)) &&
      (out.all small && (columns env z.events 0 check.arguments && (result false && result true)))
  | _ => false

def evaluate (q : Frame) (other shrunk : Bool) (env : Environment) : Option (Trail State) := do
  let z ← run q
  guard (satisfied q other shrunk env z)
  return z

structure Verified (q : Frame) (other shrunk : Bool) (env : Environment)
    (z : Trail State) : Prop where
  path : run q = some z
  attempted : 0 < z.heap.extra.indices.length
  visitedAll : z.heap.extra.indices.length = q.size ∧ z.events.length = q.size
  span : q.method = .map → z.heap.extra.output.reverse.length = q.size
  cells : z.heap.extra.output.reverse.all small = true
  arguments : Recorded env z.events 0 q.call.assertions.arguments
  answer : ∃ v, z.result = .normal v ∧ ∀ float,
    Confirmed q (resultEnv other shrunk float env) z.heap.extra.output.reverse v float
      q.call.assertions.result

variable {q : Frame} {other shrunk : Bool} {env : Environment} {z w : Trail State}

theorem evaluate_iff : evaluate q other shrunk env = some z ↔ Verified q other shrunk env z := by
  constructor
  · intro ok
    obtain ⟨_,ran,rest⟩ := unpack ok
    obtain ⟨_,done,eq⟩ := unpack rest
    cases eq
    have yes := guarded done
    rw [satisfied] at yes
    cases result : z.result with
    | typeError | throwValue => rw [result] at yes;cases yes
    | normal v =>
      rw [result] at yes
      obtain ⟨tested,tail⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨cells,logged⟩ := Bool.and_eq_true_iff.mp tail
      obtain ⟨args,results⟩ := Bool.and_eq_true_iff.mp logged
      obtain ⟨int,float⟩ := Bool.and_eq_true_iff.mp results
      obtain ⟨called,all,steps,count⟩ := of_decide_eq_true tested
      refine ⟨ran,called,⟨all,steps⟩,count,cells,columns_iff.mp args,v,result,?_⟩
      intro floating
      cases floating
      · exact check_result_iff.mp int
      · exact check_result_iff.mp float
  · intro ok
    obtain ⟨v,result,tests⟩ := ok.answer
    have yes : satisfied q other shrunk env z = true := by
      rw [satisfied,result]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ok.attempted,ok.visitedAll.1,
        ok.visitedAll.2,ok.span⟩,Bool.and_eq_true_iff.mpr ⟨ok.cells,
          Bool.and_eq_true_iff.mpr ⟨columns_iff.mpr ok.arguments,Bool.and_eq_true_iff.mpr
            ⟨check_result_iff.mpr (tests false),check_result_iff.mpr (tests true)⟩⟩⟩⟩
    rw [evaluate]
    refine repack ok.path ?_
    rw [yes]
    rfl

theorem Verified.unique (x : Verified q other shrunk env z) (y : Verified q other shrunk env w) :
    z = w := Option.some.inj (x.path.symm.trans y.path)
end JsProof.Test262.TypedRABAttempt
