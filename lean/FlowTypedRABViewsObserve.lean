import FlowResizeIterationStart

/-! Project physical iterator observations to JavaScript numbers. The
natural witnesses of a decoded row need not be unique after rounding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeViews
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (machine Code isolate require)
open Flow (Runs)
variable {k : IteratorResize.Kind} {r : Region} {p : IteratorResize.Plan}
  {e : Element} {le : Bool} {s u : IteratorResize.State} {b c : Block}
  {w : Level} {out : Answer} {x y : Row} {z : Final}

def observe : Row → Option Values.Number × Values.Number
  | .item n => (none,.ofNat n)
  | .pair i n => (some (.ofNat i),.ofNat n)

private theorem number {i j : Nat} (h : Objects.Descriptor.fresh (Indexed.number i) =
    Objects.Descriptor.fresh (Indexed.number j)) :
    Values.Number.ofNat i = .ofNat j :=
  Values.Datum.number.inj (Objects.Value.primitive.inj (Objects.Descriptor.data.inj h).1)

theorem projection {h : HeapState} {v : Objects.Value} (a : Decoded h v x) (d : Decoded h v y) :
    observe x = observe y := by
  cases a with
  | scalar seen =>
    cases d with
    | scalar raw => exact congrArg (fun n => (none,n)) (Option.some.inj (seen.symm.trans raw))
    | array => cases seen
  | @array id i v n node seen =>
    cases d with
    | scalar raw => cases raw
    | @array _ j v' m node' seen' =>
      have eq := Option.some.inj (node.symm.trans node')
      have first : Objects.Descriptor.fresh (Indexed.number i) =
          Objects.Descriptor.fresh (Indexed.number j) :=
        Option.some.inj (congrArg (fun o => o.own (Objects.Assign.indexKey 0)) eq)
      have second : Objects.Descriptor.fresh v = Objects.Descriptor.fresh v' :=
        Option.some.inj (congrArg (fun o => o.own (Objects.Assign.indexKey 1)) eq)
      cases (Objects.Descriptor.data.inj second).1
      exact Prod.ext (congrArg some (number first)) (Option.some.inj (seen.symm.trans seen'))

theorem recorded (a : Produced r e le b w x out)
    {other : Answer} (d : Produced r e le b w y other) : observe x = observe y := by
  cases Objects.Completion.normal.inj (Option.some.inj (a.step.symm.trans d.step))
  obtain ⟨_,v,h,read⟩ := a.fields
  obtain ⟨_,v',h',read'⟩ := d.fields
  have eq := Option.some.inj (h.2.1.symm.trans h'.2.1)
  have same : Objects.Descriptor.fresh v = Objects.Descriptor.fresh v' :=
    Option.some.inj (congrArg (fun o => o.own Objects.IteratorResult.valueKey) eq)
  cases (Objects.Descriptor.data.inj same).1
  exact projection read read'

theorem stillLive (a : Produced r e le b w x out)
    (d : request r e le b w =
      some (.normal (Indexed.finish layout (Indexed.stopped w)))) : False := by
  have eq := Objects.Completion.normal.inj (Option.some.inj (a.step.symm.trans d))
  have live : out.2.cursor.source = some owner := congrArg (fun u => u.cursor.source) a.position
  rw [eq] at live
  cases live

end JsProof.Test262.ResizeViews
