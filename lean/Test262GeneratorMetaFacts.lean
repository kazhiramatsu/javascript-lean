import Test262GeneratorMetaGraph
import Test262GeneratorMetaObserve

/-!
Universal laws about the distinction between generator functions,
their prototype objects, and suspended instances. Constructing a
generator never executes a captured assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

theorem standard_methods (m : Method) :
    intrinsicHeap.node m.id = some (methodObject m) ∧
    intrinsicRole m.id = .request m ∧
    ¬ Constructors.Constructible (.method m.entry) ∧
    Constructors.HelperReturns (.method m.entry) false := by
  refine ⟨?_,?_,Constructors.method_not_constructor _,Constructors.helper_false _⟩
  · cases m <;> rfl
  · cases m <;> rfl

theorem method_metadata (m : Method) :
    (methodObject m).own (key "length") = some (.data (num 1) false false true) ∧
    (methodObject m).own (key "name") = some (.data (str m.name) false false true) :=
  ⟨rfl,rfl⟩

theorem never_constructor {h : World} {i m} (helper : h.helpers = .ctor)
    (op : h.role i = .request m) :
    h.neverCtor i = some false ∧ (h.role i).constructible = false := by
  constructor
  · rw [World.neverCtor,helper,op]; rfl
  · rw [op]; rfl

theorem bad_receiver {h : World} {m v arg r} :
    h.receiverError m v arg = some r ↔
      h.validator v = none ∧ r = failAt h (.invalidReceiver m v arg) := by
  rw [World.receiverError]
  cases h.validator v with
  | none =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | some stage =>
    constructor
    · intro ok; cases ok
    · rintro ⟨falseEq,_⟩; cases falseEq

theorem primitive_rejected (h : World) (m : Method) (v : Datum) (a) :
    h.receiverError m (.primitive v) a =
      some (failAt h (.invalidReceiver m (.primitive v) a)) :=
  bad_receiver.mpr ⟨rfl,rfl⟩

theorem proto_rejected (h : World) (m : Method) (arg) {p}
    (proto : h.role p = .instanceProto) :
    h.receiverError m (.object p) arg =
      some (failAt h (.invalidReceiver m (.object p) arg)) := by
  apply bad_receiver.mpr
  rw [World.validator,proto]
  exact ⟨rfl,rfl⟩

theorem generator_rejected (h : World) (m : Method) (arg) {i code}
    (gen : h.role i = .generator code) :
    h.receiverError m (.object i) arg =
      some (failAt h (.invalidReceiver m (.object i) arg)) ∧
    (h.role i).callable = true ∧ (h.role i).constructible = false := by
  rw [bad_receiver,World.validator,gen]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem prototype_rejected (helper : Helpers) (m : Method) (arg) :
    World.receiverError {helpers := helper} m (.object generatorProto) arg =
      some (failAt {helpers := helper} (.invalidReceiver m (.object generatorProto) arg)) := rfl

theorem fresh_error (h : World) (reason : Reason) :
    h.heap.node (failAt h reason).error = none :=
  Heap.allocate_fresh h.heap {}

theorem rethrow_distinct {expected r out} (ok : rethrow (some expected) r = some out) :
    out = r ∧ expected ≠ r.error := by
  rw [rethrow] at ok
  obtain ⟨_,diff,ok⟩ := unpack ok
  cases ok
  refine ⟨rfl,fun eq => ?_⟩
  subst expected
  have no := guarded diff
  change (!(Nat.beq r.error r.error)) = true at no
  rw [Nat.beq_refl] at no
  cases no

def activation (h : World) (frame : Frame) (v : V) : V × World :=
  let (i,t) := h.fresh (.iterator (.start frame)) {prototype := some (currentPrototype v)}
  (.object i,t)

theorem starts {h : World} {f frame out}
    (ok : h.beginCall f frame = some out) :
    ∃ v, h.data f (key "prototype") = some v ∧ out = activation h frame v := by
  rw [World.beginCall] at ok
  obtain ⟨v,read,ok⟩ := unpack ok
  refine ⟨v,read,?_⟩
  cases frame with
  | mk code receiver args =>
    cases code with
    | mk names body =>
      cases body <;> cases receiver <;> cases ok <;> rfl

theorem activated (h : World) (frame : Frame) (v : V) :
    ∃ i, (activation h frame v).1 = .object i ∧ h.heap.node i = none ∧
      (activation h frame v).2.heap.node i = some {prototype := some (currentPrototype v)} ∧
      (activation h frame v).2.validator (.object i) = some (.start frame) ∧
      (activation h frame v).2.vars = h.vars := by
  let o : Object := {prototype := some (currentPrototype v)}
  refine ⟨h.heap.nodes.length,rfl,Heap.allocate_fresh h.heap o,
    Heap.node_allocate h.heap o,?_,rfl⟩
  exact congrArg Role.status (fresh_role h (.iterator (.start frame)) o)

theorem fallback {h : World} {f d t frame out} (changed : h.change f d = some t)
    (ok : t.beginCall f frame = some out) :
    ∃ i, out.1 = .object i ∧ t.heap.node i = none ∧
      out.2.heap.node i = some {prototype := some generatorProto} ∧
      out.2.validator (.object i) = some (.start frame) ∧ out.2.vars = t.vars := by
  obtain ⟨v,read,rfl⟩ := starts ok
  have eq := Option.some.inj (read.symm.trans (installed changed).2.1)
  subst v
  exact activated t frame (.primitive d)

theorem capture_on_next {h : World} {i dst receiver params args t}
    (pending : h.validator (.object i) =
      some (.start ⟨⟨params,.capture dst⟩,some receiver,args⟩))
    (assigned : h.assign dst (.object receiver) = some t) :
    resume h i = some (reply t i none) := by
  rw [resume]
  refine repack pending ?_
  have body : runBody h ⟨⟨params,.capture dst⟩,some receiver,args⟩ = some (none,t) := by
    change (do let u ← h.assign dst (.object receiver); return (none,u)) = some (none,t)
    rw [assigned]; rfl
  exact repack body rfl

theorem finish {h : World} {i} (status : h.validator (.object i) = some .done) :
    resume h i = some (reply h i none) := by
  rw [resume]
  exact repack status rfl
end JsProof.Test262.GeneratorMeta
