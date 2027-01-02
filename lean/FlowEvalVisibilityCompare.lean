import FlowEvalVisibilityWrite
import Test262EvalVisibilityObserve

/-!
Resolve typeof from the specified chain. A missing binding yields
"undefined". A present function is read from its actual owner. The
comparison publishes the inner result, then re-reads the global binding
and resolves the outer name in the updated heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalVisibilityComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open Objects.Compound
open EvalCells (Store Scope Heap localId localFrame evalId top root context inside nested enter
  outer destination owner sameHeap)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open EvalCellsComposition (reserve reserve_eq declare declare_eq publish publish_eq
  readValue readValue_eq absent absent_eq gate gate_eq instantiate instantiate_eq writeVar
  writeVar_eq compareValue compareValue_eq claim claim_eq)
open EvalVisibility (Scenario Body Test)
variable {s t u z : Store} {caller strict direct : Bool} {x : String} {v : V}
  {h : Heap} {chain : Scope} {r : Env.Record} {p : Scenario} {b : Body} {test : Test}
open Flow.Linear.Query (Reads Observes)
variable {n : Nat}


open AnnexEvalComposition (evaluate evaluate_eq)


def typeOf (chain : Scope) (x : String) (r : Env.Record) : Code Store V :=
  (absent chain x).bind fun miss =>
    if miss then .done (str "undefined")
    else (readValue chain r x).bind fun v => EvalCellsComposition.script.lift id (evaluate v .functionType)

theorem typeOf_eq (chain : Scope) (x : String) (r : Env.Record) (s : Store) :
    Reads s (typeOf chain x r) (EvalVisibility.typeOf s chain x r) := by
  rw [Reads,typeOf,sequence,absent_eq,EvalVisibility.typeOf]
  cases EvalCells.absent s chain x with
  | true => rfl
  | false =>
    dsimp only [Option.bind,Bind.bind]
    rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,sequence,readValue_eq]
    cases EvalCells.readValue s chain r x with
    | none => rfl
    | some v =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [lift_eq,evaluate_eq]
      dsimp only [EvalCellsComposition.script,projection]
      cases AnnexEval.evaluate s.script v .functionType <;> rfl

theorem unresolved (miss : Env.Resolves (context x) s.heap chain (.normal none,s.heap)) :
    Trace (typeOf chain x r) s (str "undefined") s :=
  (typeOf_eq ..).trace.mpr ⟨EvalVisibility.unresolved miss,rfl⟩

theorem defined (hit : Trace (typeOf chain x r) s (str "function") t) :
    t = s ∧ ∃ v, Trace (readValue chain r x) s v s ∧
      Trace (evaluate v .functionType) s.script (str "function") s.script := by
  obtain ⟨got,rfl⟩ := (typeOf_eq ..).trace.mp hit
  obtain ⟨v,read,called⟩ := EvalVisibility.defined got
  refine ⟨rfl,v,EvalCellsComposition.readValue_iff.mpr ⟨read,rfl⟩,trace_iff.mpr ?_⟩
  rw [evaluate_eq,called];rfl

def heap : Code Store Heap := .read fun s => .done s.heap

def expect (op : Code Store V) (expected : V) (k : Code Store Heap) :=
  op.bind fun v => require (v = expected) k

theorem expect_eq {op : Code Store V} {expected : V} {result : Option V}
    {k : Code Store Heap} {f : Option Heap} (seen : Reads s op result) (next : Reads s k f) :
    Reads s (expect op expected k) (do guard (result = some expected);f) := by
  unfold Reads at *
  rw [expect,sequence,seen]
  cases result with
  | none => rfl
  | some actual =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    rw [require]
    by_cases eq : actual = expected
    · subst actual;rw [ite_eq_left rfl,guard,ite_eq_left rfl];exact next
    · rw [ite_eq_right eq,guard,ite_eq_right (fun e => eq (Option.some.inj e))];rfl

def compare (direct : Bool) (x : String) (a b : Text) : Code Store Heap :=
  (typeOf inside x (if direct then localFrame else root)).bind fun insideType =>
   (publish "typeofInside" insideType).bind fun _ =>
    expect (readValue top root "typeofInside") (.primitive (.text a)) <|
    expect (typeOf top x root) (.primitive (.text b)) heap

theorem compare_eq (direct : Bool) (x : String) (a b : Text) (s : Store) :
    Observes s (compare direct x a b) (EvalVisibility.compare s direct x a b) := by
  rw [compare,EvalVisibility.compare,Observes,sequence]
  have first := typeOf_eq inside x (if direct then localFrame else root) s
  unfold Reads at first;rw [first]
  cases EvalVisibility.typeOf s inside x (if direct then localFrame else root) with
  | none => rfl
  | some insideType =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    rw [resume,publish_eq]
    cases s.publish "typeofInside" insideType with
    | none => rfl
    | some t =>
      apply Reads.observes
      apply expect_eq (readValue_eq ..)
      apply expect_eq (typeOf_eq ..)
      rfl

theorem compare_commits {a b : Text} (hit : Trace (compare direct x a b) s h t) :
    h = t.heap ∧ ∃ v, Trace (typeOf inside x (if direct then localFrame else root)) s v s ∧
      Trace (publish "typeofInside" v) s () t ∧
      Trace (readValue top root "typeofInside") t (.primitive (.text a)) t ∧
      Trace (typeOf top x root) t (.primitive (.text b)) t := by
  rw [compare,bind_iff] at hit
  obtain ⟨v,u,initial,rest⟩ := hit
  cases ((typeOf_eq ..).trace.mp initial).2
  obtain ⟨w,save,checks⟩ := then_iff.mp rest
  obtain ⟨p,u,lookup,next⟩ := bind_iff.mp checks
  cases (EvalCellsComposition.readValue_iff.mp lookup).2
  obtain ⟨rfl,after⟩ := require_iff.mp (Flow.VM.execution_iff.mp next)
  obtain ⟨p,z,call,last⟩ := bind_iff.mp (Flow.VM.execution_iff.mpr after)
  cases ((typeOf_eq ..).trace.mp call).2
  obtain ⟨rfl,done⟩ := require_iff.mp (Flow.VM.execution_iff.mp last)
  rw [heap,Flow.Runs.read_iff,Flow.Runs.done_iff] at done
  obtain ⟨rfl,rfl⟩ := done
  exact ⟨rfl,_,initial,save,lookup,call⟩

end JsProof.Test262.EvalVisibilityComposition
