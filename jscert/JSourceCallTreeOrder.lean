import JSourceCallTreeSites

/-!
Two sites are either disjoint operand subtrees or a nested call followed
by its parent. Their creation pairs and activation triples never overlap.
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

def Site.cells (a : Site) : List Nat :=
  [a.fn,a.fn+1,a.activation,a.activation+1,a.activation+2]

def Before (a b : Site) :=
  a.fn+2 ≤ a.activation ∧ b.fn+2 ≤ b.activation ∧
    a.activation+3 ≤ b.activation ∧ (a.activation+3 ≤ b.fn ∨ b.fn+2 ≤ a.fn)

theorem ordered (x : Flow.Val) :
    (∀ q n, (sites n x q).Pairwise Before) ∧
    (∀ args n, (children n x args).Pairwise Before) := by
  refine mutual_induction (fun _ => .nil) ?_ (fun _ => .nil) ?_
  · intro p args ih n
    rw [sites,List.pairwise_append]
    refine ⟨ih _,.cons (by intro b mem; cases mem) .nil,?_⟩
    intro a mem b elem
    obtain rfl := List.mem_singleton.mp elem
    obtain ⟨l,m,r⟩ := (bounds x).2 args _ a mem
    exact ⟨m,Nat.le_add_right _ _,r,.inr l⟩
  · intro q args first tail n
    rw [children,List.pairwise_append]
    refine ⟨first _,tail _,?_⟩
    intro a mem b elem
    obtain ⟨_,m,r⟩ := (bounds x).1 q _ a mem
    obtain ⟨l,u,_⟩ := (bounds x).2 args _ b elem
    exact ⟨m,u,by omega,.inl (Nat.le_trans r l)⟩

theorem Before.disjoint {a b : Site} (order : Before a b) :
    ∀ i ∈ a.cells, ∀ j ∈ b.cells, i ≠ j := by
  obtain ⟨_,_,_,_⟩ := order
  intro i first j second
  simp only [Site.cells,List.mem_cons,List.not_mem_nil,or_false] at first second
  omega

theorem distinct (n : Nat) (x : Flow.Val) (q : Code) :
    ((sites n x q).flatMap Site.cells).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a mem
    have split := ((bounds x).1 _ _ _ mem).2.1
    change a.cells.Nodup
    simp [Site.cells]
    <;> omega
  · exact ((ordered x).1 q n).imp (fun h => Before.disjoint h)

theorem increasing (n : Nat) (x : Flow.Val) (q : Code) :
    ((sites n x q).map Site.activation).Pairwise (fun a b => a + 3 ≤ b) :=
  List.pairwise_map.mpr (((ordered x).1 q n).imp fun h => h.2.2.1)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.ordered
#print axioms JsProof.JSCert.Source.CallTree.Before.disjoint
#print axioms JsProof.JSCert.Source.CallTree.distinct
#print axioms JsProof.JSCert.Source.CallTree.increasing
