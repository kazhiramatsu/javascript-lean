import Test262TypedArrayOrdinaryOps

/-! Correspondence with ordinary descriptor search and dispatch. A
failed Reflect.set and a setter that throws are distinct outcomes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrayIndex
open Values (Text)

inductive Effect (h : Store) (id : ObjectId) (key : Key) : Operation → Result → Prop where
  | get : Objects.Get call h id key (.object id) 4 out → Effect h id key .get out
  | has : Search h id key 4 hit → Effect h id key .has (.normal (flag hit.isSome),h)
  | own {field : Access} : h.node id = some o → observed field (o.own key) = some v →
      Effect h id key (.own field) (.normal v,h)
  | put : Objects.Set call h id key (.primitive x) (.object id) 4 out →
      Effect h id key (.put x) (Outcome.map flag out)
  | define {d : Definition} : (prepare h d).2.node id = some o →
      Objects.Properties.Applied o key (prepare h d).1 t →
      Effect h id key (.define d) (.normal .undef,(prepare h d).2.setNode id t)
  | erase : h.node id = some o → (o.own key).all Descriptor.configurable = true →
      Effect h id key .erase (.normal (flag true),h.setNode id (o.erase key))

variable {h : Store} {id : ObjectId} {key : Key} {op : Operation} {out : Result}

theorem Effect.run (ok : Effect h id key op out) : applyOp h id key op = some out := by
  cases ok with
  | get done => exact get_iff.mp done
  | has done => rw [applyOp,done.run];rfl
  | put done => rw [applyOp,set_iff.mp done];rfl
  | own hit eq =>
    rw [applyOp,hit]
    change (observed _ _).bind _ = _
    rw [eq];rfl
  | define hit done =>
    rw [applyOp,hit]
    change (Objects.Properties.define _ _ _).bind _ = _
    rw [Objects.Properties.define_iff.mpr done];rfl
  | erase hit allowed =>
    rw [applyOp,hit]
    change (if _ then _ else _) = _
    rw [ite_eq_left allowed]

theorem effect_iff : applyOp h id key op = some out ↔ Effect h id key op out := by
  refine ⟨?_,Effect.run⟩
  intro ok
  cases op with
  | get => exact .get (get_iff.mpr ok)
  | has =>
    obtain ⟨_,found,yes⟩ := Assign.bind_some_iff.mp ok
    cases yes
    exact .has (search_iff.mpr found)
  | put =>
    obtain ⟨_,result,yes⟩ := Assign.bind_some_iff.mp ok
    cases yes
    exact .put (set_iff.mpr result)
  | own =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,eq,yes⟩ := Assign.bind_some_iff.mp rest
    cases yes
    exact .own hit eq
  | define =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,done,yes⟩ := Assign.bind_some_iff.mp rest
    cases yes
    exact .define hit (Objects.Properties.define_iff.mp done)
  | erase =>
    obtain ⟨o,hit,yes⟩ := Assign.bind_some_iff.mp ok
    cases allowed : (o.own key).all Descriptor.configurable with
    | false => rw [allowed] at yes;cases yes
    | true =>
      rw [allowed] at yes
      cases yes
      exact .erase hit allowed

theorem Effect.deterministic (one : Effect h id key op out) (two : Effect h id key op other) :
    out = other := Option.some.inj (one.run.symm.trans two.run)

-- Both claims quantify over the entire byte store, including detached
-- and resized witnesses with the requested receiver identity.
theorem typed_get (ordinary : Classified key .ordinary) (a : Snapshot) :
    fetch call a h key (.object a.record.id) 4 = some out ↔ Effect h a.record.id key .get out := by
  rw [ordinary_fetch ordinary,← effect_iff];rfl

theorem typed_has (ordinary : Classified key .ordinary) (a : Snapshot) (yes : Bool) :
    has a h key 4 = some yes ↔ Effect h a.record.id key .has (.normal (flag yes),h) := by
  rw [has,select,ordinary.run,← effect_iff,applyOp]
  cases search h a.record.id key 4 with
  | none => constructor <;> intro eq <;> cases eq
  | some entry => cases entry <;> cases yes <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem typed_own (ordinary : Classified key .ordinary) (a : Snapshot)
    (node : h.node a.record.id = some o) :
    inspect a h key = some (o.own key) := own_iff.mpr (.ordinary ordinary node)

end JsProof.Test262.TypedArrayOrdinary
