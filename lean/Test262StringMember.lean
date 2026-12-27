import ObjectStringMember
import Test262StringAbruptCall

/-! Shared member evaluation for object literals and local constructors.
A copied function is the value returned by ordinary Get on the realm's
String prototype. Anonymous conversion methods get fresh identities. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMember
open Objects
open Objects.Strings.Member (Mode write Wrote write_iff)
open Values (Datum)
open StringCoercion (Frame)
open StringScripts (getter)
open StringSplitOrder (Body)
open StringCalls (Method)
open StringAbrupt (site)

inductive Init where
  | constant (d : Datum)
  | action (b : Body)
  | intrinsic (method : Method)
  deriving Lean.ToExpr

structure Property where
  key : Key
  init : Init
  deriving Lean.ToExpr

def eval (f : Frame) : Init → Option (Objects.Value × Frame)
  | .constant d => some (.primitive d,f)
  | .action b =>
    let (fn,t) := f.heap.allocate {}
    some (.object fn,⟨t,(fn,b) :: f.methods⟩)
  | .intrinsic m => do
    let (.normal fn,t) ← (site m).lookup f.heap (.object StringCalls.origin) | none
    if fn = (site m).value then return (fn,⟨t,f.methods⟩) else none

inductive Evaluated (f : Frame) : Init → Objects.Value → Frame → Prop where
  | constant : Evaluated f (.constant d) (.primitive d) f
  | action : f.heap.allocate {} = (fn,t) → f.heap.node fn = none →
      Evaluated f (.action b) (.object fn) ⟨t,(fn,b) :: f.methods⟩
  | intrinsic : StringMethodLoan.Resolved (site m) f.heap (.object StringCalls.origin) t →
      Evaluated f (.intrinsic m) (site m).value ⟨t,f.methods⟩

theorem evaluated (ok : eval f init = some (v,t)) : Evaluated f init v t := by
  cases init with
  | constant => cases ok;exact .constant
  | action => cases ok;exact .action rfl (f.heap.allocate_fresh {})
  | intrinsic =>
    obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next fn h =>
      split at rest
      next eq =>
        subst fn
        cases rest
        exact .intrinsic (StringMethodLoan.resolved read)
      next => cases rest
    next => cases rest

def steps (mode : Mode) (i : ObjectId) (f : Frame) : List Property → Option Frame
  | [] => some f
  | p :: ps => do
    let (v,t) ← eval f p.init
    let h ← write getter t.heap i p.key v mode
    steps mode i ⟨h,t.methods⟩ ps

inductive Steps (mode : Mode) (i : ObjectId) : Frame → List Property → Frame → Prop where
  | done : Steps mode i f [] f
  | step {t : Frame} : Evaluated f p.init v t →
      Wrote getter t.heap i p.key v mode h →
      Steps mode i ⟨h,t.methods⟩ tail u → Steps mode i f (p :: tail) u

theorem stepped (ok : steps mode i f ps = some u) : Steps mode i f ps u := by
  induction ps generalizing f with
  | nil => cases ok;exact .done
  | cons p ps ih =>
    obtain ⟨⟨v,t⟩,value,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,hit,next⟩ := Assign.bind_some_iff.mp rest
    exact .step (evaluated value) (write_iff.mp hit) (ih next)

end JsProof.Test262.StringMember
