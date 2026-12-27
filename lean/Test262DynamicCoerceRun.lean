import Test262DynamicCoerceRead
import Test262DynamicAwaitLiteral
import Test262DynamicErroredSeries

/-!
The two module results occupy distinct registry slots because their resolved module names are different. Only after both imports finish does the caller make the four SameValue observations. DynamicErrored.notify supplies the shared successful asyncTest callback projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open Objects.Assign (bind_some_iff)
open Objects.Conversion (Hint)
open DynamicActive (Batch Tasks)
open DynamicAwaitLiteral (Advanced result)

def assertion (v : View) (hint : Hint) (target : Datum) : Option Trace := do
  let (actual,trace) ← cast v hint
  guard (Harness.same actual target)
  return trace

theorem acceptedValue {v hint target log} (step : cast v hint = some (target,log)) :
    assertion v hint target = some log := by
  unfold assertion
  refine bind_some_iff.mpr ⟨_,step,?_⟩
  dsimp only
  rw [(Harness.same_iff _ _).mpr rfl]; rfl

def checks (p : Program) (a b : View) : Option (List Trace) := do
  let x ← assertion a .string p.left.preferred
  let y ← assertion a .number p.left.alternate
  let z ← assertion b .number p.right.preferred
  let w ← assertion b .string p.right.alternate
  return [x,y,z,w]

def logs : List Trace := [trace .string true,trace .number false,trace .number true,trace .string false]

theorem confirms {p : Program} {a b} (h : Observed a .string p.left)
    (k : Observed b .number p.right) : checks p a b = some logs := by
  unfold checks
  refine bind_some_iff.mpr ⟨_,acceptedValue h.direct,?_⟩
  refine bind_some_iff.mpr ⟨_,acceptedValue h.secondary,?_⟩
  refine bind_some_iff.mpr ⟨_,acceptedValue k.direct,?_⟩
  exact bind_some_iff.mpr ⟨_,acceptedValue k.secondary,rfl⟩

structure EndState where
  result : Async.Value
  imports : Batch
  effects : List Trace
  done : List (List Async.Value)
  tasks : Tasks
  deriving Repr

def client (p : Program) (a b : View) (left right : Bool) : Option EndState := do
  let s ← DynamicAwaitLiteral.load {} p.firstPath left 0
  let t ← DynamicAwaitLiteral.load s p.secondPath right 1
  let effects ← checks p a b
  let (done,tasks) ← DynamicErrored.notify
  return ⟨.scalar .undef,t,effects,done,tasks⟩

structure Finished (p : Program) (left right : Bool) (u : EndState) : Prop where
  resultValue : u.result = .scalar .undef
  serial : ∃ s, DynamicAwaitLiteral.load {} p.firstPath left 0 = some s ∧
    Advanced {} s p.firstPath (result 0) ∧
    DynamicAwaitLiteral.load s p.secondPath right 1 = some u.imports ∧
    Advanced s u.imports p.secondPath (result 1)
  effects : u.effects = logs
  done : u.done = [[]]
  quiet : u.tasks.unhandled = [] ∧ u.tasks.queue = [] ∧
    u.tasks.lookup 1 = some (.settled ModuleDynamic.returned)

theorem finishClient {p : Program} {a b} (h : Observed a .string p.left)
    (k : Observed b .number p.right) (left right : Bool) :
    ∃ u, client p a b left right = some u ∧ Finished p left right u := by
  obtain ⟨s,first,one⟩ := DynamicAwaitLiteral.start.object p.firstPath left 0
  obtain ⟨t,second,two⟩ := one.quiet.object p.secondPath right 1
  refine ⟨⟨.scalar .undef,t,logs,[[]],?_⟩,?_,rfl,⟨s,first,one,second,two⟩,rfl,rfl,?_⟩
  · exact (DynamicErrored.notify.getD ([],{})).2
  · unfold client
    refine bind_some_iff.mpr ⟨s,first,?_⟩
    refine bind_some_iff.mpr ⟨t,second,?_⟩
    refine bind_some_iff.mpr ⟨_,confirms h k,?_⟩
    rfl
  · exact ⟨rfl,rfl,rfl⟩

theorem Finished.responses {p left right u} (h : Finished p left right u) :
    u.imports.tasks.lookup 0 = some (.settled (result 0)) ∧
    u.imports.tasks.lookup 1 = some (.settled (result 1)) ∧
    u.imports.requests = [⟨0,.literal p.firstPath,p.firstPath,[]⟩,
      ⟨1,.literal p.secondPath,p.secondPath,[]⟩] ∧
    u.imports.tasks.unhandled = [] ∧ u.imports.tasks.queue = [] := by
  obtain ⟨s,_,one,_,two⟩ := h.serial
  have count : s.tasks.fresh = 1 := one.count
  refine ⟨(two.keep _ ?_).trans one.answer,?_,?_,two.quiet.clean,two.quiet.idle⟩
  · rw [count]; exact Nat.zero_lt_succ _
  · have answer := two.answer
    rw [count] at answer
    exact answer
  · rw [two.request,one.request,count]; rfl

end JsProof.Test262.DynamicCoerce
