import Test262StringEvalArgs

/-! Direct eval of one argument in an ordinary string method call.
Both an immediate string and a newly constructed object use the
actual method identity obtained before argument evaluation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEvalCall
open Objects
open Values (Text Datum)
open StringCalls (Method)
open StringFactory (Frame)
open StringScripts (World)
open StringAbrupt (site)

inductive Base where
  | text (s : Text)
  | localObject (build : StringFactory.Build)
  deriving Lean.ToExpr

def initial : Frame := ⟨⟨StringCalls.initial,[]⟩,[]⟩

def start : Base → Option (Objects.Value × Frame)
  | .text s => some (.primitive (.text s),initial)
  | .localObject b => do
    let f ← StringFactory.setup b StringCalls.initial
    let .object i ← f.scope.heap.extra.read b.instanceName | none
    return (.object i,f)

inductive Started : Base → Objects.Value → Frame → Prop where
  | text : Started (.text s) (.primitive (.text s)) initial
  | localObject : StringFactory.Prepared b StringCalls.initial f →
      f.scope.heap.extra.read b.instanceName = some (.object i) →
      Started (.localObject b) (.object i) f

theorem started (ok : start b = some (r,f)) : Started b r f := by
  cases b with
  | text => cases ok;exact .text
  | localObject =>
    obtain ⟨g,run,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp next
    split at done
    next => cases done;exact .localObject (StringFactory.prepared run) read
    next => cases done

structure Program where
  base : Base
  method : Method
  inputs : Args
  expected : Datum
  deriving Lean.ToExpr

def Program.test (p : Program) :=
  StringFactory.Expected.normal (.strict p.expected)

def run (allow : Text → Bool) (p : Program) : Option Bool := do
  let (r,f) ← start p.base
  let (.normal fn,t) ← (site p.method).lookup f.scope.heap r | none
  if fn = (site p.method).value then
    let (vs,h) ← args allow p.inputs t
    let out ← (p.method.plan r vs).run f.ops h
    return StringFactory.observe p.method p.test out
  else none

def check (p : Program) := decide (run (fun _ => true) p = some true)

def Verified (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
  (∃ r f t vs h out, Started p.base r f ∧
    StringMethodLoan.Resolved (site m) f.scope.heap r t ∧
    Evaluated p.inputs t vs h ∧
    Strings.Executes f.ops h (m.plan r vs) out ∧
    Strings.Effects f.ops h out.events out.result out.heap ∧
    StringFactory.Observed m f h (m.plan r vs) p.test out) ∧
  (∀ allow : Text → Bool, run allow p = some true ↔ allow p.inputs.source = true)

theorem accepted {allow : Text → Bool} (ok : run allow p = some true) :
    allow p.inputs.source = true := by
  obtain ⟨⟨r,f⟩,_,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,_,rest⟩ := Assign.bind_some_iff.mp next
  split at rest
  next =>
    split at rest
    next =>
      obtain ⟨⟨_,_⟩,read,_⟩ := Assign.bind_some_iff.mp rest
      exact (evaluated read).1
    next => cases rest
  next => cases rest

theorem permit {a : Args} {allow : Text → Bool} (yes : allow a.source = true)
    (ok : args (fun _ => true) a h = some (vs,t)) : args allow a h = some (vs,t) := by
  obtain ⟨⟨first,y⟩,prior,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,read,tail⟩ := Assign.bind_some_iff.mp rest
  exact Assign.bind_some_iff.mpr ⟨(first,y),prior,
    Assign.bind_some_iff.mpr ⟨v,LiteralEval.policy.mpr ⟨yes,(LiteralEval.policy.mp read).2⟩,tail⟩⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨⟨r,f⟩,beginCall,next⟩ := Assign.bind_some_iff.mp (of_decide_eq_true ok)
  obtain ⟨z,read,rest⟩ := Assign.bind_some_iff.mp next
  split at rest
  next fn t =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨⟨vs,h⟩,inputs,ran⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨out,exactStep,done⟩ := Assign.bind_some_iff.mp ran
      have trace := Strings.run_iff.mp exactStep
      refine ⟨StringCalls.specified _,⟨r,f,t,vs,h,out,started beginCall,
        StringMethodLoan.resolved read,(evaluated inputs).2,trace,Strings.effects trace,
        StringFactory.observed exactStep (Option.some.inj done)⟩,?_⟩
      intro allow
      refine ⟨accepted,fun yes => ?_⟩
      refine Assign.bind_some_iff.mpr ⟨(r,f),beginCall,Assign.bind_some_iff.mpr ⟨_,read,?_⟩⟩
      dsimp only
      rw [ite_eq_left rfl]
      exact Assign.bind_some_iff.mpr ⟨(vs,h),permit yes inputs,ran⟩
    next => cases rest
  next => cases rest

end JsProof.Test262.StringEvalCall
