import JSourceCallVisitExamples

/-!
A receiver has no call label. The root call has path [] and each
path component is a zero-based argument index. The linked module
uses one-based invocation IDs in preorder, even for duplicate exports.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open CallVisit
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

variable {α : Type}

def atPath (q : Tree α) : List Nat → Option (Tree α)
  | [] => some q
  | i :: path =>
    match q with
    | .input => none
    | .call _ args => args[i]?.bind (fun child => atPath child path)

def deeper (p : Nat × List Nat) := p.1 :: p.2
def shift (p : Nat × List Nat) := (p.1+1,p.2)

mutual
def addresses : Tree α → List (List Nat)
  | .input => []
  | .call _ args => [] :: (childPaths args).map deeper
def childPaths : List (Tree α) → List (Nat × List Nat)
  | [] => []
  | q :: args => (addresses q).map (fun path => (0,path)) ++ (childPaths args).map shift
end

def pathFor (q : Tree α) : Nat → Option (List Nat)
  | 0 => none
  | id+1 => (addresses q)[id]?

theorem root_path (q : Tree α) : atPath q [] = some q := by rw [atPath]

theorem leaf_path (i : Nat) (path : List Nat) :
    atPath (.input : Tree α) (i :: path) = none := by rw [atPath]

theorem call_path (p : α) (args : List (Tree α)) (i : Nat) (path : List Nat) :
    atPath (.call p args) (i :: path) = args[i]?.bind (fun child => atPath child path) := by
  rw [atPath]

theorem address_count :
    (∀ q : Code, (addresses q).length = (terms q).length) ∧
    (∀ args : List Code, (childPaths args).length = (declarations args).length) := by
  refine mutual_induction rfl ?_ rfl ?_
  · intro p args ih
    rw [addresses,List.length_cons,List.length_map,ih,terms,List.length_cons]
  · intro q args first rest
    rw [childPaths,List.length_append,List.length_map,List.length_map,first,rest,
      declarations,List.length_append]

theorem text_addresses :
    (∀ q : Code, addresses (raw q) = addresses q) ∧
    (∀ args : List Code, childPaths (spellings args) = childPaths args) := by
  refine mutual_induction rfl ?_ rfl ?_
  · intro p args ih
    rw [raw,addresses,addresses,ih]
  · intro q args first rest
    rw [spellings,childPaths,childPaths,first,rest]

theorem text_pathFor (parsed : CallTree.parse text = some q) (id : Nat) :
    pathFor text id = pathFor q id := by
  rw [(parse_iff.mp parsed).1]
  cases id with
  | zero => rfl
  | succ id => rw [pathFor,pathFor,text_addresses.1]

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.root_path
#print axioms JsProof.JSCert.Source.CallOrder.leaf_path
#print axioms JsProof.JSCert.Source.CallOrder.call_path
#print axioms JsProof.JSCert.Source.CallOrder.address_count
#print axioms JsProof.JSCert.Source.CallOrder.text_addresses
#print axioms JsProof.JSCert.Source.CallOrder.text_pathFor
