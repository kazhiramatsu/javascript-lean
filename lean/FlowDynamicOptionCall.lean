import FlowDynamicOptionDispatch

/-!
The observed trace records the exact accessor and proxy log. The
private heap remains available to the virtual machine up to the final
action. A rejection and a host request are disjoint even when a callback
would have thrown the same value at a later stage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

def inspectOptions (o : Options) (name : Values.Text) : Plan :=
  match o.eval with
  | .primitive .undef => .done (.request name [])
  | .object i => .read fun h => fetch (read h i withKey) (afterRead o name)
  | _ => .done (.reject .optionsType)

theorem inspect_eq (o : Options) (name : Values.Text) (s : DynamicOption.Heap) :
    result (inspectOptions o name) s = options o name s := by
  rw [inspectOptions,options]
  cases o.eval with
  | object i =>
    rw [result,effect]
    dsimp only
    rcases read s i withKey with _|out
    · rfl
    · exact afterRead_eq _ _ out _
  | primitive d => cases d <;> rfl
  | _ => rfl

def dispatchPlan (o : Options) (out : Objects.Outcome Log Objects.Value) : Plan :=
  .write out.2 <| match out.1 with
  | .throwValue err => failed err
  | .normal (.primitive (.text text)) => inspectOptions o text
  | _ => .blocked "unsupported specifier conversion"

theorem dispatch_eq (o : Options) (out : Objects.Outcome Log Objects.Value)
    (s : DynamicOption.Heap) : result (dispatchPlan o out) s = dispatch o out := by
  obtain ⟨answer,h⟩ := out
  cases answer with
  | throwValue e => exact failed_eq e h
  | typeError => rfl
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | text text => exact inspect_eq o text h
      | _ => rfl
    | _ => rfl

def invoke (c : Call) : Plan :=
  .read fun h => fetch
    (Objects.Conversion.Exotic.run methods 1 h (some .string) c.specifier.eval)
    (dispatchPlan c.options)

theorem invoke_eq (c : Call) : result (invoke c) (realm c.options) = c.evaluate := by
  rw [result,invoke,effect,Call.evaluate,convert]
  rcases Objects.Conversion.Exotic.run methods 1 (realm c.options)
      (some .string) c.specifier.eval with _|out
  · rfl
  · exact dispatch_eq c.options out _

def Trace (c : Call) (out : DynamicOption.Outcome) : Prop :=
  ∃ h, Flow.VM.Trace expansion (Flow.VM.start (invoke c) (realm c.options))
    (Flow.VM.start (.done out.1) h) ∧ h.extra = out.2

variable {c : Call} {out : DynamicOption.Outcome}

theorem trace_iff : Trace c out ↔ Applied c out := by
  rw [← evaluated,← invoke_eq,result]
  constructor
  · rintro ⟨_,trace,log⟩
    rw [Flow.Linear.trace_iff.mp trace,Option.map_some,snapshot,log]
  · intro ok
    obtain ⟨⟨a,h⟩,step,eq⟩ := Objects.Assign.map_some ok
    cases eq
    exact ⟨h,Flow.Linear.trace_iff.mpr step,rfl⟩

theorem unique {other : DynamicOption.Outcome}
    (a : Trace c out) (b : Trace c other) : out = other :=
  (trace_iff.mp a).unique (trace_iff.mp b)

theorem exclusive {reason : Reason} {name : Values.Text} {attrs : List (Values.Text × Values.Text)}
    {early later : Log} (reject : Trace c (.reject reason,early)) :
    ¬ Trace c (.request name attrs,later) := by
  intro sent
  cases unique reject sent

theorem first_throw (o : Options) :
    Trace ⟨.throwing,o⟩ (.reject .original,[.toString]) :=
  trace_iff.mpr (evaluated.mp (conversion_first o))

theorem getter_throw (name : Values.Text) :
    Trace ⟨.text name,.withGetter⟩ (.reject .original,[.withGetter]) :=
  trace_iff.mpr (evaluated.mp (with_raised name))

theorem keys_throw (name : Values.Text) :
    Trace ⟨.text name,.proxy .abrupt⟩ (.reject .original,[.keys]) :=
  trace_iff.mpr (evaluated.mp (ownkeys_raised name))

end JsProof.Test262.DynamicOptionComposition
