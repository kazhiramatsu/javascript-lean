import Test262StringSplitObject
import Test262StringMethodLoan

/-! Bind closed conversion objects in source order. Conversion methods
remain available across subsequent calls. The callee and the original
receiver are resolved before evaluating arguments. A method transfer
uses ordinary Get and Set, including inheritance of a borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCoercion
open Objects
open StringScripts (World)
open StringCalls (Input Target remember)
open StringMethodLoan (Site)
open StringSplitOrder (Methods Entries)

structure Frame where
  heap : World
  methods : Methods := []

inductive Decl where
  | bind (name : String) (init : Input)
  | literal (name : String) (entries : Entries)
  deriving Lean.ToExpr

def declare (f : Frame) : Decl → Option Frame
  | .bind name input => do
    let (v,h) ← input.eval f.heap
    return ⟨remember name v h,f.methods⟩
  | .literal name entries => do
    let (v,h,ms) ← StringSplitOrder.load f.heap f.methods (.object entries)
    return ⟨remember name v h,ms⟩

inductive Declared (f : Frame) : Decl → Frame → Prop where
  | bind : Input.eval input f.heap = some (v,h) →
      Declared f (.bind name input) ⟨remember name v h,f.methods⟩
  | literal : StringSplitOrder.Loaded f.heap f.methods (.object entries) v h ms →
      Declared f (.literal name entries) ⟨remember name v h,ms⟩

theorem declared (ok : declare f d = some next) : Declared f d next := by
  cases d with
  | bind =>
    obtain ⟨⟨v,h⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .bind hit
  | literal =>
    obtain ⟨⟨v,h,ms⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .literal (StringSplitOrder.loaded hit)

def setup (f : Frame) : List Decl → Option Frame
  | [] => some f
  | d :: ds => (declare f d).bind fun t => setup t ds

inductive Prepared : Frame → List Decl → Frame → Prop where
  | done : Prepared f [] f
  | cons : Declared f d t → Prepared t ds u → Prepared f (d :: ds) u

theorem prepared (ok : setup f ds = some next) : Prepared f ds next := by
  induction ds generalizing f with
  | nil => cases ok;exact .done
  | cons d ds ih =>
    obtain ⟨mid,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (declared step) (ih rest)

def install (site : Site) (h : World) : Option Target → Option World
  | none => some h
  | some dest => StringMethodLoan.transfer site h dest

inductive Installed (site : Site) (h : World) : Option Target → World → Prop where
  | skip : Installed site h none h
  | transfer : StringMethodLoan.Transferred site h target u → Installed site h (some target) u

theorem installed (ok : install site h dest = some u) : Installed site h dest u := by
  cases dest with
  | none => cases ok;exact .skip
  | some => exact .transfer (StringMethodLoan.transferred ok)

structure Call where
  base : Input
  args : List Input
  deriving Lean.ToExpr

def resolve (site : Site) (h : World) (c : Call) :
    Option (Objects.Value × List Objects.Value × World) := do
  let (r,t) ← c.base.eval h
  let (.normal fn,u) ← site.lookup t r | none
  if fn = site.value then return (r,← StringCalls.args c.args u)
  else none

def Ready (site : Site) (h : World) (c : Call)
    (r : Objects.Value) (vs : List Objects.Value) (final : World) :=
  ∃ t u, c.base.eval h = some (r,t) ∧ StringMethodLoan.Resolved site t r u ∧
    StringCalls.Arguments c.args u vs final

theorem ready (ok : resolve site h c = some (r,vs,final)) : Ready site h c r vs final := by
  obtain ⟨⟨x,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn u =>
    split at rest
    next yes =>
      subst fn
      obtain ⟨⟨args,z⟩,argv,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨t,u,first,StringMethodLoan.resolved read,StringCalls.evaluated argv⟩
    next => cases rest
  next => cases rest

end JsProof.Test262.StringCoercion
