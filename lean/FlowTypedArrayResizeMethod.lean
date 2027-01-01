import FlowTypedArrayResizeStores

/-!
Method resolution uses the concrete prototype and the actual updated
buffer extent. After the entry check the source fragment records
callback counts and fresh-result kinds as summaries. Byte mutations
are expanded individually by the continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


open TypedArrayDetachComposition (lookupMember)

def enterMethod (fb : Calls Unit) (s : Setup) (k : Element) (c : Call) :
    Code State TypedArrayResize.Outcome :=
  (isolate () (lookupMember fb (s.layout k) c.op.name)).bind fun hit =>
    .read fun a =>
      let h := (s.layout k).store (.live a.extent.bytes)
      match TypedArrayBrands.call h (.object hit.1.id) target c.args.values with
      | some (.fail .bounds) => .done .bounds
      | none => .done (body k s.count c)
      | _ => .blocked "unexpected typed array entry"

theorem enter_eq {c : Call} (ok : c.supported = true)
    (fb : Calls Unit) (s : Setup) (k : Element) (a : State) :
    effect (enterMethod fb s k c) a = some (applied s k a.extent.bytes c,a) := by
  rw [enterMethod,Flow.Linear.sequence,isolate_eq,TypedArrayDetachComposition.lookup_eq,c.op.located]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [effect,(invoked ok s k a.extent.bytes).2,applied]
  by_cases fit : s.endByte k ≤ a.extent.bytes
  · rw [ite_eq_left fit,ite_eq_left fit];rfl
  · rw [ite_eq_right fit,ite_eq_right fit];rfl

theorem enter_iff {c : Call} (ok : c.supported = true) {outcome : TypedArrayResize.Outcome} :
    Trace (enterMethod fb s k c) a outcome t ↔
      Application s k a.extent.bytes c outcome ∧ a = t := by
  rw [Trace,trace_iff,enter_eq ok,Option.some.injEq,Prod.mk.injEq,applied_iff ok]

def advance (s : Setup) (k : Element) (le : Bool) (a : State) (ev : Event) : State :=
  ⟨ev.extent,ev.commit s k le a.extent a.bytes⟩

def step (fb : Calls Unit) (s : Setup) (k : Element) (le : Bool)
    (item : Step) (resources : Bool) : Code State Event :=
  (request k item.request resources).bind fun ok =>
  (enterMethod fb s k item.method).bind fun outcome =>
  .read fun now =>
    (writes s k le (outcome.writes.targets s.count)).bind fun _ =>
      .done ⟨ok,now.extent,outcome⟩

theorem step_eq (ok : item.valid = true) (fb : Calls Unit) (s : Setup) (k : Element)
    (le resources : Bool) (a : State) :
    effect (step fb s k le item resources) a =
      let ev := dispatch s k a.extent item resources
      some (ev,advance s k le a ev) := by
  obtain ⟨small,legal⟩ := Bool.and_eq_true_iff.mp ok
  rw [step,Flow.Linear.sequence,request_eq small]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,enter_eq legal]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,Flow.Linear.sequence,writes_eq]
  rfl

theorem step_iff (ok : item.valid = true) :
    Trace (step fb s k le item resources) a ev t ↔
      Occurs s k a.extent item resources ev ∧ t = advance s k le a ev := by
  rw [Trace,trace_iff,step_eq ok,← dispatch_iff ok]
  dsimp only
  rw [Option.some.injEq,Prod.mk.injEq]
  exact and_congr_right fun eq => by rw [← eq]; exact eq_comm

end JsProof.Test262.TypedArrayResizeComposition
