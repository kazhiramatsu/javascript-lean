import Test262StringConcatBox
import Test262StringAbrupt
import ObjectStringRequire

/-! Function.prototype.call resolves before argument evaluation and
forwards the original first value without implicit boxing. When concat
throws, either the receiver conversion failed or the trace identifies
the successful prefix and the single argument which failed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringConcatEffect
open Objects
open Strings.Require (supplied)
open Strings.Require renaming receiver → thisArg
open StringConcat (site callSite method initial)
open StringScripts (World State)
open StringCoercion (Frame)
open StringSplitOrder (ops)
open StringBuild (capacity)
open Values (Text)

structure Forward where
  scope : StringLoan.Setup
  args : List StringCalls.Input
  binder : String
  expected : Text
  deriving Lean.ToExpr

def forward (h : World) (xs : List StringCalls.Input) :
    Option (List Objects.Value × World) := do
  let (.normal fn,t) ← site.lookup h (.object StringCalls.origin) | none
  if fn = site.value then
    let (.normal target,u) ← callSite.lookup t fn | none
    if target = callSite.value then StringCalls.args xs u else none
  else none

def Forwarded (h : World) (xs : List StringCalls.Input) (vs : List Objects.Value) (z : World) :=
  ∃ t u, StringMethodLoan.Resolved site h (.object StringCalls.origin) t ∧
    StringMethodLoan.Resolved callSite t site.value u ∧ StringCalls.Arguments xs u vs z

theorem forwarded (ok : forward h xs = some (vs,z)) : Forwarded h xs vs z := by
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next fn t =>
    split at rest
    next same =>
      subst fn
      obtain ⟨found,lookup,call⟩ := Assign.bind_some_iff.mp rest
      split at call
      next target u =>
        split at call
        next eq =>
          subst target
          exact ⟨t,u,StringMethodLoan.resolved read,StringMethodLoan.resolved lookup,
            StringCalls.evaluated call⟩
        next => cases call
      next => cases call
    next => cases rest
  next => cases rest

def Forward.run (p : Forward) : Option World := do
  let f ← StringLoan.setup site initial p.scope
  let (vs,h) ← forward f.heap p.args
  let ⟨.throwValue (.primitive (.text actual)),u,_⟩ ←
    method.run capacity (ops f.methods) h (thisArg vs) (supplied vs) | none
  if actual = p.expected ∧ u.extra.read p.binder = none then return u else none

def Failed (f : Frame) (vs : List Objects.Value) (h : World) (err : Objects.Value)
    (z : World) (log : List Strings.Event) :=
  let op := ops f.methods
  let x := thisArg vs
  let rest := supplied vs
  Strings.Build.Execution op h (method.recipe capacity x rest) ⟨.throwValue err,z,log⟩ ∧
    (∀ (A : Type) (k : Strings.Require.Continue State A),
      Strings.Require.call k h vs = k h x rest) ∧
    ((Strings.toText op h x = some (.throwValue err,z) ∧
      log = [.text x (.throwValue err)]) ∨
      ∃ s t tail, Strings.toText op h x = some (.normal s,t) ∧
        Strings.Build.Aborts op capacity err t s rest z tail ∧ log = .text x (.normal s) :: tail)

def Caught (p : Forward) (z : World) :=
  ∃ f vs h events, StringLoan.Prepared site initial p.scope f ∧ Forwarded f.heap p.args vs h ∧
    Failed f vs h (.primitive (.text p.expected)) z events ∧
    ((StringCast.Frame.mk z []).write p.binder (.primitive (.text p.expected))).heap.extra.read
      p.binder = some (.primitive (.text p.expected)) ∧
    Harness.strict (.text p.expected) (.text p.expected) = true ∧ z.extra.read p.binder = none

theorem caught {p : Forward} (ok : p.run = some z) : Caught p z := by
  obtain ⟨f,beginning,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,h⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next actual u events =>
    split at done
    next yes =>
      cases done
      rw [yes.1] at ran
      obtain ⟨valid,stopped⟩ := Strings.Build.stopped_iff.mp ran
      exact ⟨f,vs,h,events,StringLoan.prepared beginning,forwarded called,
        ⟨Strings.Build.run_iff.mp ran,fun _ k => Strings.Require.resume valid k h,stopped⟩,
        StringCast.read_back _ _ _,decide_eq_true rfl,yes.2⟩
    next => cases done
  next => cases done

inductive Program where
  | retain (b : Box)
  | handle (p : Forward)
  deriving Lean.ToExpr

def check : Program → Bool
  | .retain b => b.run.isSome
  | .handle p => p.run.isSome

def Verified (p : Program) :=
  StringBuild.Listed .concat ∧
    ∃ z, match p with | .retain b => Kept b z | .handle x => Caught x z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨StringConcat.intrinsic.1,?_⟩
  cases p with
  | retain b =>
    cases hit : b.run with
    | none => rw [check,hit] at ok;cases ok
    | some z => exact ⟨z,kept hit⟩
  | handle x =>
    cases hit : x.run with
    | none => rw [check,hit] at ok;cases ok
    | some z => exact ⟨z,caught hit⟩

end JsProof.Test262.StringConcatEffect
