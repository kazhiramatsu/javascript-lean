import JSourceNestedExamples

/-!
The source interface is a finite tree of unary exports supplied as
strings. Leaves read the supplied receiver. A call may have zero, one,
or many actual arguments. Every occurrence creates its own closure.
The source format specifies the call structure directly.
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

inductive Tree (α : Type) where
  | input
  | call (fn : α) (args : List (Tree α))

abbrev Code := Tree Package
abbrev Text := Tree String

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

theorem mutual_induction {α : Type} {P : Tree α → Prop} {Q : List (Tree α) → Prop}
    (here : P .input) (call : ∀ f args, Q args → P (.call f args)) (nil : Q [])
    (cons : ∀ a as, P a → Q as → Q (a :: as)) :
    (∀ t, P t) ∧ (∀ ts, Q ts) :=
  ⟨Tree.rec here call nil cons,Tree.rec_1 here call nil cons⟩

mutual
def terms : Code → List Package
  | .input => []
  | .call p args => p :: declarations args
def declarations : List Code → List Package
  | [] => []
  | t :: more => terms t ++ declarations more
end

mutual
def raw : Code → Text
  | .input => .input
  | .call p args => .call p.text (spellings args)
def spellings : List Code → List Text
  | [] => []
  | q :: more => raw q :: spellings more
end

mutual
def expression : Code → E .t_expr
  | .input => F.expr_this_0
  | .call p args => Invoke.immediate p.cmds (Binding.origin p.text) (operands args)
def operands : List Code → List (E .t_expr)
  | [] => []
  | q :: more => expression q :: operands more
end

mutual
def value (x : Flow.Val) : Code → Flow.Val
  | .input => x
  | .call p args => Param.result p.cmds (values x args)
def values (x : Flow.Val) : List Code → List Flow.Val
  | [] => []
  | q :: more => value x q :: values x more
end

theorem lengths (x : Flow.Val) (args : List Code) :
    (operands args).length = args.length ∧ (values x args).length = args.length ∧
      (spellings args).length = args.length := by
  induction args with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons q args ih =>
    simp only [operands,values,spellings,List.length_cons,ih.1,ih.2.1,ih.2.2,and_self]

theorem argument (x : Flow.Val) (hit : args[j]? = some q) :
    (values x args)[j]? = some (value x q) := by
  induction args generalizing j with
  | nil => cases hit
  | cons t ts ih =>
    cases j with
    | zero =>
      have eq : t = q := Option.some.inj hit
      subst t
      rfl
    | succ j => exact ih hit

theorem verified (p : Package) (args : List Code) :
    Flow.Verified (Pipe.functions 0 (terms (.call p args))) (Pipe.contracts 0 (terms (.call p args))) :=
  Pipe.verified (by rw [terms]; intro h; cases h)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.mutual_induction
#print axioms JsProof.JSCert.Source.CallTree.lengths
#print axioms JsProof.JSCert.Source.CallTree.argument
#print axioms JsProof.JSCert.Source.CallTree.verified
