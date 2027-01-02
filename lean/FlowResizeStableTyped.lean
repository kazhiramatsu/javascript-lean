import FlowResizeStableEntry
import Test262TypedRABStableStage
import FlowTypedViewValidation
import FlowTypedArrayMember

/-! Invoke the direct indexed loop with the same closure, preserving
its length snapshot, callback events and unmodified source bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail IteratorResizeCallback.State}
open Flow.Callback
open Objects.TypedArrays (Witness)
open TypedRABStable (supported)
variable {a : TypedRABStable.Query}

def typed (a : TypedRABStable.Query) (vs : Views) (s : Buffer) (big : Bool) (n : Nat) : Call :=
  let p := a.plan vs s big n
  Typed.walk a.call p.hooks.get p p.loop.begin 0 p.length

theorem traversal_iff :
    Issued (typed a vs s big n) out ↔
    let p := a.plan vs s big n
    Objects.TypedArrays.Callback.Traversal p initial p.loop.begin 0 out := by
  let p := a.plan vs s big n
  have supports : Typed.Supports closure a.call p.hooks.get p :=
    ⟨fun _ _ _ => rfl,invoke a.call⟩
  rw [issued_iff]
  rw [← Typed.trace_iff supports,Typed.Trace,Flow.VM.execution_iff]
  exact Iff.rfl

def validate (w : Witness) :=
  Flow.TypedValidation.enter (TypedSpeciesDefault.expose w) (fun _ => w.capacity) (.object w.id)

theorem validate_iff {w : Witness} {status : Objects.Completion Witness} :
    Trace (validate w) () status () ↔ TypedRABCallback.validated w = status :=
  Flow.TypedValidation.enter_iff

def Pulled (a : TypedRABStable.Query) (vs : Views) (s : Buffer) (e : Element)
    (le : Bool) (b : Block) (n : Nat) (out : Trail IteratorResizeCallback.State) :=
  let r := a.view vs
  let p := a.plan vs s (format e).big n
  r.length s.size = some n ∧
  Trace (validate (r.record e b)) () (.normal (r.record e b)) () ∧
  Compared (typed a vs s (format e).big n) a.call out ∧
  (∀ event, event ∈ out.events → ∃ i progress x, i < n ∧
    Trace (ResizeAccess.read r e le i) b x b ∧ event = p.event progress i x) ∧
  out.events.length ≤ n

theorem pulled_iff :
    Pulled a vs s e le b n out ↔ TypedRABStable.Completed a vs s e le b n out := by
  constructor
  · rintro ⟨live,accepted,⟨issued,verified⟩,reads,limit⟩
    refine ⟨live,validate_iff.mp accepted,traversal_iff.mp issued,?_,limit,observed_iff.mp verified⟩
    intro event member
    obtain ⟨i,p,x,lt,read,eq⟩ := reads event member
    exact ⟨i,p,x,lt,(ResizeAccess.read_iff.mp read).1,eq⟩
  · rintro ⟨live,accepted,issued,reads,limit,verified⟩
    refine ⟨live,validate_iff.mpr accepted,⟨traversal_iff.mpr issued,observed_iff.mpr verified⟩,?_,limit⟩
    intro event member
    obtain ⟨i,p,x,lt,read,eq⟩ := reads event member
    exact ⟨i,p,x,lt,ResizeAccess.read_iff.mpr ⟨read,rfl⟩,eq⟩

end JsProof.Test262.ResizeStable
