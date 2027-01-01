import FlowDataViewBytesScope

/-!
Named coercion methods are logged on the index path, after branding.
They return a primitive that still undergoes its planned conversion.
Setting a value reuses exactly the same mechanism as range checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def index (o : Offset) : DataViewFlow.Coerce State Nat :=
  match o.called with
  | none => DataViewFlow.coerce o.plan
  | some m =>
    (DataViewFlow.invokeHook m.id m.key).bind fun _ => DataViewFlow.coerce o.plan

theorem converted (args : Arguments) :
    DataViewFlow.Converts (index args.offset) args.conversions.index := by
  intro s
  obtain ⟨receiver,⟨plan,called⟩,value,little⟩ := args
  cases called with
  | none => exact DataViewFlow.coerces plan s
  | some m =>
    obtain ⟨id,key,ret⟩ := m
    cases key with
    | valueOf => exact DataViewFlow.coerces plan (Offset.invoke s (some ⟨id,.valueOf,ret⟩))
    | toString => exact DataViewFlow.coerces plan (Offset.invoke s (some ⟨id,.toString,ret⟩))

def enter (slots : Slots) (op : Operation) (args : Arguments) : Code World (Except Failure Access) :=
  inside (DataViewFlow.ordered slots args.receiver op args.conversions (index args.offset)
    (DataViewFlow.coerce args.value))

theorem enter_eq (slots : Slots) (op : Operation) (args : Arguments) (h : World) :
    effect (enter slots op args) h =
      let (reply,next) := prepare slots args.receiver op args.conversions h.scope
      some (reply,{h with scope := next}) := by
  rw [enter,inside_eq,DataViewFlow.ordered_eq (op:=op) (input:=args.conversions)
    (converted args) (DataViewFlow.coerces args.value)]
  cases prepare slots args.receiver op args.conversions h.scope
  rfl

theorem enters {slots : Slots} {op : Operation} {args : Arguments} {answer : Except Failure Access} :
    Trace (enter slots op args) h answer t ↔
      Prepares slots args.receiver op args.conversions h.scope (answer,t.scope) ∧
      t.methods = h.methods ∧ t.writes = h.writes := by
  rw [Trace,trace_iff,enter_eq,← prepares_iff]
  cases prepare slots args.receiver op args.conversions h.scope with
  | mk result last =>
    constructor
    · intro same
      cases same
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨same,methods,writes⟩
      cases same
      rw [← methods,← writes]

end JsProof.Test262.DataViewBytesComposition
