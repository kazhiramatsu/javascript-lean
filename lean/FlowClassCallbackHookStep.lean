import FlowClassCallbackSubstitute

/-! Hook replacement preserves callable validation, species selection,
    sparse reads, callback invocation and the choice to emit an indexed value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Callback.Replacement
variable {W Q P A B : Type} {left : System W Q Reply} {right : System W P Reply}
variable {x : Effects W Q} {y : Effects W P}

theorem Hooks.select (ok : Hooks left right x y) (callable r i n) :
    Same left right (Algorithm.select x.allocate callable r i n)
      (Algorithm.select y.allocate callable r i n) := by
  cases callable with
  | false => exact Same.done _
  | true =>
    rw [Algorithm.select,Algorithm.select,ite_eq_left rfl,ite_eq_left rfl]
    cases r.method.allocation n with
    | none => exact Same.done _
    | some len => exact (ok.allocate i len).chain fun _ => Same.done _

theorem Hooks.prepare (ok : Hooks left right x y) (r) :
    Same left right (Algorithm.prepare x r) (Algorithm.prepare y r) := by
  apply (ok.box r.receiver).chain
  intro i
  apply (ok.get i _).chain
  intro value
  apply (ok.convert value).chain
  intro n
  apply (ok.callable r.callback).bind
  exact fun b => ok.select b r i (Objects.ArraySearch.toLength n)

theorem Hooks.read (ok : Hooks left right x y) (i k) :
    Same left right (Algorithm.read x i k) (Algorithm.read y i k) := by
  apply (ok.get i k).chain
  exact fun _ => Same.done _

theorem Hooks.probe (ok : Hooks left right x y) (q k) :
    Same left right (Algorithm.probe x q k) (Algorithm.probe y q k) := by
  rw [Algorithm.probe,Algorithm.probe]
  cases q.method.probe with
  | includes => exact ok.read _ _
  | _ =>
    apply (ok.has _ _).chain
    intro hit
    cases hit with
    | false => exact Same.done _
    | true => exact ok.read _ _

theorem Hooks.store (ok : Hooks left right x y) (q k v p) :
    Same left right (Algorithm.store x.create q k v p) (Algorithm.store y.create q k v p) := by
  rw [Algorithm.store,Algorithm.store]
  cases q.target with
  | none => exact Same.blocked _
  | some i =>
    apply (ok.create i k v).chain
    exact fun _ => Same.done _

theorem Hooks.result (ok : Hooks left right x y) (q p k v answer) :
    Same left right (Algorithm.result x.create q p k v answer)
      (Algorithm.result y.create q p k v answer) := by
  rw [Algorithm.result,Algorithm.result]
  cases q.method with
  | map => exact ok.store _ _ _ _
  | filter =>
    cases truth answer with
    | true => exact ok.store _ _ _ _
    | false => exact Same.done _
  | _ => exact Same.done _

theorem Hooks.present (ok : Hooks left right x y) (q p k v) :
    Same left right (Algorithm.present x.create x.invoke q p k v)
      (Algorithm.present y.create y.invoke q p k v) := by
  rw [Algorithm.present,Algorithm.present]
  cases q.callFor p k v with
  | none => exact Same.done _
  | some call =>
    apply (ok.invoke call).chain
    exact fun answer => ok.result q p k v answer

end JsProof.Flow.Callback.Replacement
