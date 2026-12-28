import ObjectRegExpMutableConstruct

/-! A successful clone freezes the source and flag strings that were
supplied to its allocator. No later call on a different object can
supply either string to the cloned matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpConstructor
open Values (Text)
variable {S : Type} {ops : Ops S} {h t : Heap S} {s f : Text}

theorem primitive_text (r : Ops S) (h : Heap S) (s : Text) :
    Strings.toText r.strings h (.primitive (.text s)) =
      if Strings.allowed s then some (.normal s,h) else none := by
  change Option.map (fun r : Completion Text => (r,h))
    (if Strings.allowed s then some (.normal s) else none) = _
  split <;> rfl

theorem snapshot
    (ok : Constructed ops f (.primitive (.text s)) h (.normal m,t)) :
    m.pattern = some s ∧ m.flags = some f ∧ ops.accepts s f = true ∧
    ∃ u, Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),u) ∧ u.node m.id = none := by
  cases ok with
  | normal path made =>
    rename_i v u
    obtain ⟨rfl,fresh,_,init⟩ := made
    have value := initialize_iff.mpr init
    rw [initPattern,convert,ite_eq_right (by intro eq;cases eq),primitive_text] at value
    split at value
    case isFalse => cases value
    change Outcome.after (Strings.toText ops.strings (u.allocate (raw ops.proto)).2
      (.primitive (.text f))) (write ops (u.allocate (raw ops.proto)).1 s) = _ at value
    rw [primitive_text] at value
    split at value
    case isFalse => cases value
    change write ops (u.allocate (raw ops.proto)).1 s f (u.allocate (raw ops.proto)).2 = _ at value
    obtain ⟨valid,set⟩ := write_iff.mp value
    cases set with
    | normal ran same =>
      split at same
      · cases same;exact ⟨rfl,rfl,valid,_,path,fresh⟩
      · cases same

theorem frozen_after {sources : Sources S} {u : Heap S}
    (read : ops.strings.isRegExp h (.object i) = some (.normal answer,u))
    (slot : sources u i = some s)
    (ok : BuiltOn ops sources h i f (.normal m,t)) :
    m.pattern = some s ∧ m.flags = some f ∧ ops.accepts s f = true :=
  let z := snapshot ((post_source read slot).mp ok)
  ⟨z.1,z.2.1,z.2.2.1⟩

end JsProof.Objects.RegExpConstructor
