import JSourceCallOrderDiagnose

/-!
Two syntactically identical arguments reach identical resets with
identical worlds. Both occurrences remain in the VM log. A rule on
the update fails at the first occurrence. A rule on invocation number
three fails at the second call instead.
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
open Flow (Request World Reply Action)
variable {A B : Type} {a : A} {b : B} {u : World}
  {xs ys : List Point} {plan : Action A} {next : A → Action B}

open Pipe (keep reset)

def twice : Code := .call keep [.call reset [.input],.call reset [.input]]
def spelling : CallTree.Text := .call keep.text [.call reset.text [.input],.call reset.text [.input]]
def firstChild (n : Nat) : Event := ⟨1,⟨n+2,n+4,reset,[Flow.flag true]⟩⟩
def repeatedTest (s : World) (b : Bool) : Point :=
  (Param.request true false,Param.state (localState s .undef) (Flow.flag b))

def itinerary (s : World) : List Point :=
  [(.invoke 2 .undef [Flow.flag true],s), repeatedTest s true, repeatedTest s false,
   (.invoke 3 .undef [Flow.flag true],s), repeatedTest s true, repeatedTest s false,
   (.invoke 1 .undef [Flow.flag false,Flow.flag false],s)]

theorem parse_twice : CallTree.parse spelling = some twice := by kernel_rfl

theorem duplicate_log (n : Nat) (s : World) : emitted twice n (Flow.flag true) s = itinerary s :=
  rfl

theorem duplicate_steps (s : World) :
    Journal (Flow.expand (moduleFor twice)) (initial twice (Flow.flag true) s)
      (itinerary s) (Flow.VM.start (.done (.ok (Flow.flag false))) s) :=
  machine twice 0 (Flow.flag true) s

def badReset (n : Nat) (s : World) : Probe :=
  ⟨firstChild n,Param.request true false,Param.state (localState s .undef) (Flow.flag false)⟩

def badCall (n : Nat) (s : World) : Probe :=
  ⟨lastChild n (Flow.flag true),.invoke 3 .undef [Flow.flag true],s⟩

theorem first_duplicate (n : Nat) (s : World) :
    check beforeReset n (Flow.flag true) s spelling = .refused (badReset n s) ∧
      First beforeReset twice n (Flow.flag true) s (badReset n s) ∧
      (earlier beforeReset twice n (Flow.flag true) s).length = 2 ∧
      locate spelling (badReset n s) = some [0] := by
  have scanEq : scan beforeReset n twice (Flow.flag true) s = some (badReset n s) := rfl
  exact ⟨refused.mpr ⟨_,parse_twice,CallOrder.first_iff.mp scanEq⟩,
    CallOrder.first_iff.mp scanEq,rfl,rfl⟩

theorem second_duplicate (n : Nat) (s : World) :
    check withoutThird n (Flow.flag true) s spelling = .refused (badCall n s) ∧
      First withoutThird twice n (Flow.flag true) s (badCall n s) ∧
      (earlier withoutThird twice n (Flow.flag true) s).length = 3 ∧
      locate spelling (badCall n s) = some [1] := by
  have scanEq : scan withoutThird n twice (Flow.flag true) s = some (badCall n s) := rfl
  exact ⟨refused.mpr ⟨_,parse_twice,CallOrder.first_iff.mp scanEq⟩,
    CallOrder.first_iff.mp scanEq,rfl,rfl⟩

theorem identical_syntax :
    atPath spelling [0] = atPath spelling [1] ∧
    pathFor spelling 2 = some [0] ∧ pathFor spelling 3 = some [1] :=
  ⟨rfl,rfl,rfl⟩

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.parse_twice
#print axioms JsProof.JSCert.Source.CallOrder.duplicate_log
#print axioms JsProof.JSCert.Source.CallOrder.duplicate_steps
#print axioms JsProof.JSCert.Source.CallOrder.first_duplicate
#print axioms JsProof.JSCert.Source.CallOrder.second_duplicate
#print axioms JsProof.JSCert.Source.CallOrder.identical_syntax
