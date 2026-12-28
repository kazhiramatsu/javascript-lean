import Test262DescriptorBagWorld

/-! A getter can update the Script flag after testing the receiver.
Object and function expressions allocate on each evaluation. Recording
the calls separately also exposes the order of observable effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects

def prototype : HasInstance.Read Extra := fun h i => do
  let o ← h.node i
  return (.normal o.prototype,h)

def observe (h : Store) (receiver : V) : Observe → Option Bool
  | .equal g => some (Test262.Properties.same receiver (.object g.slot))
  | .instanceOf family => do
    let .object i := receiver | none
    let (.normal answer,_) ← HasInstance.follow prototype family.proto h.nodes.length h i | none
    return answer

theorem observed_instance {h : Store} {i family result}
    (ok : observe h (.object i) (.instanceOf family) = some result) :
    ∃ t, HasInstance.Visited prototype family.proto h i (.normal result,t) := by
  rw [observe] at ok
  obtain ⟨⟨c,t⟩,ran,tail⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases tail
  | normal b =>
    cases tail
    exact ⟨_,HasInstance.visited ran⟩

theorem observed_global (h : Store) (x : V) (g : Global) :
    observe h x (.equal g) = some true ↔ x = .object g.slot := by
  rw [observe,Option.some.injEq,Test262.Properties.same_iff]

def record (h : Store) (event : Event) : Store :=
  { h with extra := { h.extra with
      events := event :: h.extra.events,
      result := event.observed.getD h.extra.result } }

def literal (h : Store) (o : Object) : Outcome Extra V :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def callable : Object := {prototype := some Family.function.proto}

def produce (h : Store) : Product → Outcome Extra V
  | .empty => literal h plain
  | .value x => literal h (plain.put (key "value") (.fresh (.primitive x)))
  | .invalid x => (.normal (.primitive x),h)
  | .setter =>
    let (j,t) := h.allocate callable
    let updated := { t with extra := { t.extra with setters := j :: t.extra.setters } }
    literal updated (plain.put (key "set") (.fresh (.object j)))

def invoke : Calls Extra := fun fn receiver args h =>
  match h.extra.getters.lookup fn with
  | none => (.typeError,h)
  | some b =>
    match b.observe with
    | none => produce (record h ⟨fn,receiver,args,none⟩) b.produce
    | some test =>
      match observe h receiver test with
      | none => (.typeError,h)
      | some flag => produce (record h ⟨fn,receiver,args,some flag⟩) b.produce

def hooks : Properties.Hooks Extra :=
  ⟨invoke,fun h i => h.extra.setters.contains i || (h.extra.getters.lookup i).isSome⟩

theorem produce_log (h : Store) (body : Product) :
    (produce h body).2.extra.events = h.extra.events ∧
    (produce h body).2.extra.result = h.extra.result := by
  cases body <;> exact ⟨rfl,rfl⟩

theorem observed_getter {h : Store} {fn receiver args test product result}
    (found : h.extra.getters.lookup fn = some ⟨some test,product⟩)
    (checked : observe h receiver test = some result) :
    let out := invoke fn receiver args h
    out = produce (record h ⟨fn,receiver,args,some result⟩) product ∧
    out.2.extra.events = ⟨fn,receiver,args,some result⟩ :: h.extra.events ∧
    out.2.extra.result = result := by
  simp only [invoke,found,checked]
  exact ⟨True.intro,produce_log (record h ⟨fn,receiver,args,some result⟩) product⟩

theorem fresh_result (h : Store) (o : Object) :
    ∃ i t, literal h o = (.normal (.object i),t) ∧ h.node i = none ∧
      t.node i = some o ∧ ∀ j p, h.node j = some p → t.node j = some p :=
  ⟨_,_,rfl,Heap.allocate_fresh h o,Heap.node_allocate h o,
    fun _ _ hit => Heap.allocate_preserves hit _⟩

end JsProof.Test262.DescriptorBag
