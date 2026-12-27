import Test262StringFactoryMethod

/-! A sequence of assignments to the actual target. The constructor
uses its new receiver. Prototype assignments are a separate sequence
on the object read from the function's prototype property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFactory
open Objects
open Values (Datum)
open StringScripts (World getter)
open Strings.Member (write Wrote)

inductive Expr where
  | simple (init : StringMember.Init)
  | parameter
  | dynamic (closure : Closure)
  deriving Lean.ToExpr

structure Assignment where
  key : Key
  rhs : Expr
  deriving Lean.ToExpr

def init (f : Frame) (arg : Datum) : Expr → Option (Objects.Value × Frame)
  | .simple x => do
    let (v,t) ← StringMember.eval f.scope x
    return (v,⟨t,f.closures⟩)
  | .parameter => some (.primitive arg,f)
  | .dynamic c =>
    let (fn,h) := f.scope.heap.allocate {}
    some (.object fn,⟨⟨h,f.scope.methods⟩,(fn,c) :: f.closures⟩)

inductive Initialized (f : Frame) (arg : Datum) : Expr → Objects.Value → Frame → Prop where
  | simple : StringMember.Evaluated f.scope x v t →
      Initialized f arg (.simple x) v ⟨t,f.closures⟩
  | parameter : Initialized f arg .parameter (.primitive arg) f
  | dynamic : f.scope.heap.allocate {} = (fn,t) → f.scope.heap.node fn = none →
      Initialized f arg (.dynamic c) (.object fn)
        ⟨⟨t,f.scope.methods⟩,(fn,c) :: f.closures⟩

theorem initialized (ok : init f arg x = some (v,t)) : Initialized f arg x v t := by
  cases x with
  | parameter => cases ok;exact .parameter
  | dynamic => cases ok;exact .dynamic rfl (f.scope.heap.allocate_fresh {})
  | simple =>
    obtain ⟨⟨value,h⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .simple (StringMember.evaluated hit)

def Frame.next (f : Frame) (h : World) : Frame := ⟨⟨h,f.scope.methods⟩,f.closures⟩

def apply (i : ObjectId) (arg : Datum) (f : Frame) : List Assignment → Option Frame
  | [] => some f
  | a :: tail => do
    let (v,t) ← init f arg a.rhs
    let h ← write getter t.scope.heap i a.key v .assignment
    apply i arg (t.next h) tail

inductive Applied (i : ObjectId) (arg : Datum) : Frame → List Assignment → Frame → Prop where
  | done : Applied i arg f [] f
  | step {t : Frame} : Initialized f arg a.rhs v t →
      Set getter t.scope.heap i a.key v (.object i) 3 (.normal true,h) →
      Applied i arg (t.next h) rest u → Applied i arg f (a :: rest) u

theorem applied (ok : apply i arg f body = some u) : Applied i arg f body u := by
  induction body generalizing f with
  | nil => cases ok;exact .done
  | cons a tail ih =>
    obtain ⟨⟨v,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,write,more⟩ := Assign.bind_some_iff.mp rest
    cases Strings.Member.write_iff.mp write with
    | assignment set => exact .step (initialized read) set (ih more)

end JsProof.Test262.StringFactory
