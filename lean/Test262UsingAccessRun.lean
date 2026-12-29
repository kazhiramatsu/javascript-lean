import Test262UsingAccessGet
import Test262CompletionsValue

/-!
The receiver check is inside the disposer. Compare the argument of the recorded call with the post-lookup reference. Getter effects survive until the final assertions. Only the selected, already captured method can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket Captured Disposed)
open UsingOrder (Created hint begin Succeeded success)

def retained (sub : Subject) (i : ObjectId) (f : Frame) :=
  UsingRun.capture (hooks sub f.env) f.env.family i f.heap

def checkReceiver (f : Frame) (h : World) (item : Ticket) : Bool :=
  decide (ResourceEffect.lookup f.env h "resource" = some item.call.thisArg)

def execute (p : Program) (f : Frame) : Option Frame := do
  let id ← ResourceEffect.ref f.env f.heap "resource"
  let (item,t) ← retained p.subject id f
  guard (f.env.family = hint p.async)
  guard (item.wrapped = (p.async && decide (p.subject.stored = .sync)))
  guard (checkReceiver f t item)
  let result ← UsingRun.dispose f.env f.env.family [item] (.ok .undef) t
  let .ok .undef := result.1 | none
  ResourceEffect.run p.after {f with heap:=result.2}

def run (p : Program) : Option Frame := do
  let f ← begin p.async p.preparation
  execute p f

structure Worked (p : Program) (f u : Frame) : Prop where
  witness : ∃ i item t h, ResourceEffect.ref f.env f.heap "resource" = some i ∧
    Captured (hooks p.subject f.env) f.env.family i f.heap item t ∧
    f.env.family = hint p.async ∧
    item.wrapped = (p.async && decide (p.subject.stored = .sync)) ∧
    item.receiver = i ∧ item.call.args = [] ∧
    ResourceStack.Reads f.env.family t f.env.scope "resource" item.call.thisArg ∧
    Disposed f.env f.env.family [item] (.ok .undef) t [item.call] (.ok .undef,h) ∧
    ResourceEffect.Trace p.after {f with heap:=h} u

theorem worked {p f u} (ok : execute p f = some u) : Worked p f u := by
  obtain ⟨i,id,rest⟩ := unpack ok
  obtain ⟨⟨item,t⟩,found,rest⟩ := unpack rest
  obtain ⟨_,kind,rest⟩ := unpack rest
  obtain ⟨_,wrapper,rest⟩ := unpack rest
  obtain ⟨_,check,rest⟩ := unpack rest
  obtain ⟨⟨result,h⟩,dispose,last⟩ := unpack rest
  have selection := UsingRun.captured found
  have held : ResourceEffect.lookup f.env t "resource" = some item.call.thisArg :=
    of_decide_eq_true (guarded check)
  cases result with
  | error => cases last
  | ok v =>
    cases v with
    | primitive d =>
      cases d <;> try cases last; done
      exact ⟨i,item,t,h,id,selection,gate.mp kind,gate.mp wrapper,
        selection.selection.1,rfl,(ResourceEffect.looked_up held).2,UsingRun.disposed dispose,
        ResourceEffect.executed last⟩
    | _ => cases last

def verify (mode : Nat) (p : Program) :=
  decide (p.mode = mode) && p.shape && (run p).any fun f => success p.async f.heap

/-- Success of an assertion inside a method does not give the
surrounding declaration a non-empty completion. The call to the
outer asyncTest, a direct function call, and an assertion after
disposal each produce a real undefined instead. -/
def Program.propagates (p : Program) : Bool :=
  !p.async && !p.functionScope && p.after.isEmpty

def Program.statementList (p : Program) : Completions.Completion :=
  let block := Completions.empty
  let scope := if p.functionScope then Completions.undefined else block
  let result := Completions.append Completions.empty scope
  if p.async then Completions.undefined
  else if p.after.isEmpty then result else Completions.append result Completions.undefined

def Program.scriptResult (p : Program) (strict : Bool) : V :=
  let prev := if strict then Completions.returned (.text (GeneratorMeta.ascii "use strict"))
    else Completions.empty
  .primitive (Completions.append prev p.statementList).asValue.datum

theorem Program.ending (p : Program) (strict : Bool) :
    p.scriptResult strict = if strict && p.propagates then str "use strict" else .undef := by
  unfold scriptResult statementList propagates
  cases p.async <;> cases p.functionScope <;> cases p.after.isEmpty <;> cases strict <;> rfl

structure Passed (mode : Nat) (p : Program) : Prop where
  labels : p.mode = mode
  shape : p.shape = true
  result : ∀ strict, p.scriptResult strict = if strict && p.propagates then str "use strict" else .undef
  ran : ∃ f t, Created p.async p.preparation f ∧ Worked p f t ∧ Succeeded p.async t.heap

theorem verified {mode p} (ok : verify mode p = true) : Passed mode p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,p.ending,?_⟩
  have h := ok.2
  cases exit : run p with
  | none => rw [exit] at h;cases h
  | some t =>
    rw [exit] at h
    obtain ⟨f,setup,go⟩ := unpack exit
    exact ⟨f,t,UsingOrder.created setup,worked go,UsingOrder.succeeded h⟩

end JsProof.Test262.UsingAccess
