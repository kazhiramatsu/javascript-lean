import Test262UsingThrowTrial
import Test262UsingAbortedCall
import Test262UsingAccessInput

/-!
The second initializer calls the hoisted getResource declaration. Its source throws a fresh intrinsic Error. It never registers a second disposer. The loop version initializes its private counter to zero but cannot evaluate the first test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAborted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingThrow (Work)
open UsingRun (Ticket)
open UsingOrder (hint)
open ResourceStack (load Reads load_iff)

structure Program where
  async : Bool
  method : Family
  loop : Bool
  expected : Bool
  deriving Repr, Lean.ToExpr

def Program.access (p : Program) : UsingAccess.Program :=
  ⟨p.async,false,.single p.method (decide (p.method = .async)) (.write false),.changed p.expected⟩

def Program.preparation (p : Program) : List ResourceEffect.Op :=
  List.append p.access.preparation [.functionDef "getResource" throwsError]

def prepare (p : Program) (f : Frame) : Option Work := do
  guard (f.env.family = hint p.async)
  let i ← ResourceEffect.ref f.env f.heap "resource"
  let (item,h) ← UsingRun.capture (ResourceEffect.hooks f.env) f.env.family i f.heap
  guard (item.wrapped = (p.async && decide (p.method = .sync)))
  let (error,t) ← fail {f with heap:=h}
  return ⟨f.env,[item],.error error,t⟩

def Prepared (p : Program) (f : Frame) (w : Work) : Prop :=
  ∃ i item h error, f.env.family = hint p.async ∧
    ResourceEffect.ref f.env f.heap "resource" = some i ∧
    UsingRun.Captured (ResourceEffect.hooks f.env) f.env.family i f.heap item h ∧
    item.receiver = i ∧ item.wrapped = (p.async && decide (p.method = .sync)) ∧
    Failed {f with heap:=h} error w.heap ∧
    w.env = f.env ∧ w.items = [item] ∧ w.prior = .error error

theorem prepared {p f w} (ok : prepare p f = some w) : Prepared p f w := by
  obtain ⟨_,hint,rest⟩ := unpack ok
  obtain ⟨i,got,rest⟩ := unpack rest
  obtain ⟨⟨item,h⟩,found,rest⟩ := unpack rest
  obtain ⟨_,wrapped,rest⟩ := unpack rest
  obtain ⟨⟨v,t⟩,err,last⟩ := unpack rest
  cases last
  have cap := UsingRun.captured found
  exact ⟨i,item,h,v,gate.mp hint,got,cap,cap.selection.1,gate.mp wrapped,failed err,rfl,rfl,rfl⟩

end JsProof.Test262.UsingAborted
