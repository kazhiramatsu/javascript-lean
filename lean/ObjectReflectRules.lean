import ObjectReflect

/-! The target test has priority over any conversion. Abrupt
completions retain exactly the heap of the failing operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection
variable {S : Type} {op : Ops S} {h t u : Heap S} {m : Method}
  {i : ObjectId} {target v e attrs : Value} {args : List Value}
  {p : Plan} {out : Outcome S Value} {k : Key}

theorem descriptor_iff {r : Outcome S Properties.Fields} :
    Properties.toDescriptor op.attributes h h.nodes.length attrs = some r ↔
      DescriptorRead op h attrs r := by
  cases attrs with
  | object => exact Properties.convert_iff
  | _ => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem called_iff : op.beginCall h i p = some out ↔ Called op h i p out := by
  cases p with
  | plain => exact Iff.rfl
  | keyed => exact Outcome.after_iff (fun _ => Conversion.StringKey.run_iff) (fun _ _ => Iff.rfl)
  | define =>
    exact Outcome.after_iff (fun _ => Conversion.StringKey.run_iff)
      (fun _ _ => Outcome.after_iff (fun _ => descriptor_iff) (fun _ _ => Iff.rfl))

theorem run_iff : run op h m target args = some out ↔ Executes op h m target args out := by
  cases target with
  | object => exact called_iff
  | _ => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem unique {other : Outcome S Value} (first : Executes op h m target args out)
    (second : Executes op h m target args other) : out = other :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

theorem primitive (notObject : ∀ i, target ≠ .object i) (op : Ops S) (h : Heap S)
    (m : Method) (args : List Value) :
    run op h m target args = some (.typeError,h) := by
  cases target with
  | object j => exact False.elim (notObject j rfl)
  | _ => rfl

theorem failed_key (failed : op.KeyRead h v (.throwValue e,t)) (build : Key → Action) :
    op.beginCall h i (.keyed v build) = some (.throwValue e,t) :=
  called_iff.mpr (Outcome.Follows.thrown failed)

theorem key_before_descriptor (failed : op.KeyRead h v (.throwValue e,t))
    (attrs : Value) : run op h .define (.object i) [v,attrs] = some (.throwValue e,t) :=
  run_iff.mpr (Outcome.Follows.thrown failed)

theorem missing_attributes (failed : op.KeyRead h v (.throwValue e,t)) :
    run op h .define (.object i) [v] = some (.throwValue e,t) :=
  run_iff.mpr (Outcome.Follows.thrown failed)

theorem failed_attributes (key : op.KeyRead h v (.normal k,t))
    (failed : DescriptorRead op t attrs (.throwValue e,u)) :
    run op h .define (.object i) [v,attrs] = some (.throwValue e,u) :=
  run_iff.mpr (Outcome.Follows.normal key (Outcome.Follows.thrown failed))

theorem implicit_receiver (v : Value) (i : ObjectId) (x : Value) :
    plan i (input [v]) .read = .keyed v (fun k => .read k (.object i)) ∧
    plan i (input [v,x]) .write = .keyed v (fun k => .write k x (.object i)) :=
  ⟨rfl,rfl⟩

theorem explicit_receiver (v : Value) (i : ObjectId) (x r : Value) :
    plan i (input [v,r]) .read = .keyed v (fun k => .read k r) ∧
    plan i (input [v,x,r]) .write = .keyed v (fun k => .write k x r) :=
  ⟨rfl,rfl⟩

end JsProof.Objects.Reflection
