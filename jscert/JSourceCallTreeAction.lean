import JSourceCallTreeForm

/-!
Declarations are numbered in preorder. Each operand sees its own block
of names in the same module. Calls wait for every operand to finish,
including the ones beyond the single formal parameter.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

theorem split_table (linked : Pipe.Linked m cs i (ps ++ qs)) :
    Pipe.Linked m cs i ps ∧ Pipe.Linked m cs (i + ps.length) qs := by
  constructor
  · intro j p hit
    apply linked
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    exact hit
  · intro j p hit
    rw [Nat.add_assoc]
    apply linked
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact hit

mutual
def run (m : Flow.Module) (x : Flow.Val) (i : Nat) : Code → Flow.Action Flow.Val
  | .input => Flow.Act.pure x
  | .call _ args =>
    Flow.Act.bind (gather m x (i+1) args) fun vs => Flow.call m (Pipe.label i) vs .undef
def gather (m : Flow.Module) (x : Flow.Val) (i : Nat) : List Code → Flow.Action (List Flow.Val)
  | [] => Flow.Act.pure []
  | q :: rest => Flow.Act.bind (run m x i q) fun v =>
    Flow.Act.bind (gather m x (i + (terms q).length) rest) fun vs => Flow.Act.pure (v :: vs)
end

theorem guarded (m : Flow.Module) (cs : Flow.Contracts) (s : Flow.World) (x : Flow.Val) :
    (∀ q i, Pipe.Linked m cs i (terms q) →
      Flow.Runs (Flow.guarded m cs) (run m x i q) s (.ok (value x q)) s) ∧
    (∀ args i, Pipe.Linked m cs i (declarations args) →
      Flow.Runs (Flow.guarded m cs) (gather m x i args) s (.ok (values x args)) s) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · exact fun i _ => .done
  · intro p args ih i linked
    rw [terms] at linked
    have row : Pipe.Row m cs i p := linked (j := 0) rfl
    rw [run]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,ih _ (Pipe.Linked.tail linked),row.run .undef (values x args) s⟩
  · exact fun i _ => .done
  · intro q rest first tail i linked
    rw [declarations] at linked
    obtain ⟨one,more⟩ := split_table linked
    rw [gather]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,first _ one,Flow.Runs.bind_iff.mpr ⟨_,_,tail _ more,.done⟩⟩

def moduleFor (q : Code) := Pipe.functions 0 (terms q)
def program (q : Code) (x : Flow.Val) := run (moduleFor q) x 0 q

theorem execute (q : Code) (x : Flow.Val) (s : Flow.World) (checked : Bool) :
    Flow.Runs (Pipeline.machine (terms q) checked) (program q x) s (.ok (value x q)) s := by
  have hasPolicy := (guarded _ _ s x).1 q 0 (Pipe.linked (terms q))
  cases checked with
  | false => exact hasPolicy.erase
  | true => exact hasPolicy

theorem runs_iff (q : Code) (x : Flow.Val) (checked : Bool) (s t : Flow.World) (out : Flow.Reply) :
    Flow.Runs (Pipeline.machine (terms q) checked) (program q x) s out t ↔
      out = .ok (value x q) ∧ t = s := by
  have ok := execute q x s checked
  exact ⟨fun h => h.deterministic ok,fun pair => by rw [pair.1,pair.2]; exact ok⟩

theorem permits (q : Code) (x : Flow.Val) (s : Flow.World) {request}
    (visit : Flow.Visits (Flow.expand (moduleFor q)) (program q x) s request t) :
    Flow.permit (moduleFor q) (Pipe.contracts 0 (terms q)) request t := by
  have wp : Flow.wp (Flow.guarded (moduleFor q) (Pipe.contracts 0 (terms q)))
      (program q x) (fun _ _ => True) s := ⟨_,_,execute q x s true,trivial⟩
  exact (Flow.wp.policy_iff.mp wp).2 request t visit

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.split_table
#print axioms JsProof.JSCert.Source.CallTree.guarded
#print axioms JsProof.JSCert.Source.CallTree.execute
#print axioms JsProof.JSCert.Source.CallTree.runs_iff
#print axioms JsProof.JSCert.Source.CallTree.permits
