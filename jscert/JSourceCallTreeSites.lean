import JSourceCallTreeAction

/-!
A site records two distinct moments. The closure is allocated on entry
to a call expression. Activation waits until all operand evaluations
have returned. Sites are listed in activation order.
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

def endAt (n : Nat) (q : Code) := n + 5 * (terms q).length
def endArgs (n : Nat) (args : List Code) := n + 5 * (declarations args).length

theorem call_end (n : Nat) (p : Package) (args : List Code) :
    endAt n (.call p args) = endArgs (n+2) args + 3 := by
  rw [endAt,terms,List.length_cons,endArgs]
  omega

theorem cons_end (n : Nat) (q : Code) (args : List Code) :
    endArgs n (q :: args) = endArgs (endAt n q) args := by
  rw [endArgs,declarations,List.length_append,endArgs,endAt]
  omega

structure Site where
  fn : Nat
  activation : Nat
  source : Package
  inputs : List Flow.Val

def Site.output (a : Site) := Param.result a.source.cmds a.inputs

def callSite (n : Nat) (x : Flow.Val) (p : Package) (args : List Code) : Site :=
  ⟨n,endArgs (n+2) args,p,values x args⟩

mutual
def sites (n : Nat) (x : Flow.Val) : Code → List Site
  | .input => []
  | .call p args => children (n+2) x args ++ [callSite n x p args]
def children (n : Nat) (x : Flow.Val) : List Code → List Site
  | [] => []
  | q :: rest => sites n x q ++ children (endAt n q) x rest
end

theorem counts (x : Flow.Val) :
    (∀ q n, (sites n x q).length = (terms q).length) ∧
    (∀ args n, (children n x args).length = (declarations args).length) := by
  refine mutual_induction (fun _ => rfl) ?_ (fun _ => rfl) ?_
  · intro p args ih n
    rw [sites,List.length_append,ih,terms,List.length_cons]
    rfl
  · intro q rest head tail n
    rw [children,List.length_append,head,tail,declarations,List.length_append]

def Fits (n last : Nat) (a : Site) :=
  n ≤ a.fn ∧ a.fn + 2 ≤ a.activation ∧ a.activation + 3 ≤ last

theorem bounds (x : Flow.Val) :
    (∀ q n, ∀ a ∈ sites n x q, Fits n (endAt n q) a) ∧
    (∀ args n, ∀ a ∈ children n x args, Fits n (endArgs n args) a) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · intro n a mem; cases mem
  · intro p args ih n a mem
    rw [sites] at mem
    rw [call_end]
    rcases List.mem_append.mp mem with sub|own
    · obtain ⟨l,m,r⟩ := ih _ a sub
      exact ⟨by omega,m,by omega⟩
    · obtain rfl := List.mem_singleton.mp own
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _,Nat.le_refl _⟩
  · intro n a mem; cases mem
  · intro q rest head tail n a mem
    rw [children] at mem
    rw [cons_end]
    rcases List.mem_append.mp mem with first|other
    · obtain ⟨l,m,r⟩ := head _ _ first
      exact ⟨l,m,Nat.le_trans r (Nat.le_add_right _ _)⟩
    · obtain ⟨l,m,r⟩ := tail _ _ other
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) l,m,r⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.call_end
#print axioms JsProof.JSCert.Source.CallTree.cons_end
#print axioms JsProof.JSCert.Source.CallTree.counts
#print axioms JsProof.JSCert.Source.CallTree.bounds
