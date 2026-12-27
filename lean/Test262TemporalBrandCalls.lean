import Test262TemporalBrandArgument

/-!
Sequence the expressions used as explicit receivers. Each exception is
caught before the next assertion starts. Preserve symbol freshness and
all allocations across the entire list of calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open GeneratorMeta (V key)
open IntrinsicOwn (HasSlot Reads)

variable {S : Type}

inductive ReceiverStep (r : Realm) (s : Site) (w : World S) :
    Receiver → V → World S → Prop where
  | scalar : ReceiverStep r s w (.scalar d) (.primitive d) w
  | symbol : ReceiverStep r s w .symbol (.symbol w.symbol) {w with symbol := w.symbol+1}
  | plain : ReceiverStep r s w .plain (.object w.heap.nodes.length)
      (w.push {prototype := some r.objectProto} none)
  | constructorObject : Reads w.heap r.root (key s.owner.name) (.object r.ctor) →
      ReceiverStep r s w .constructorObject (.object r.ctor) w
  | prototypeObject : Reads w.heap r.root (key s.owner.name) (.object r.ctor) →
      Reads w.heap r.ctor (key "prototype") (.object (r.prototype s.owner)) →
      ReceiverStep r s w .prototypeObject (.object (r.prototype s.owner)) w
  | instanceValue : Constructed r w p i t →
      ReceiverStep r s w (.instanceValue p) (.object i) t

variable {r : Realm} {s : Site} {w t u : World S}

theorem bare_denied {i} (empty : w.internal i = none) (gate : Gate) :
    gate.allows w.slots (.object i) = false := by
  cases gate with
  | unconditional => rfl
  | require f => rw [Gate.allows,carries,World.slots,empty]

theorem receiver {x : Receiver} (pre : Bare r s w) (ok : x.invalid s.gate = true) :
    ∃ v t, ReceiverStep r s w x v t ∧ w.extendsHeap t ∧ s.gate.allows t.slots v = false := by
  cases x with
  | scalar v =>
    refine ⟨_,_,.scalar,World.unchanged _,?_⟩
    cases s.gate <;> rfl
  | symbol =>
    refine ⟨_,_,.symbol,⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩,?_⟩
    cases s.gate <;> rfl
  | plain =>
    refine ⟨_,_,.plain,World.push_preserves _ _ _,?_⟩
    exact bare_denied (World.push_state _ _ none).2.2.1 _
  | constructorObject =>
    exact ⟨_,_,.constructorObject (HasSlot.read pre.first),World.unchanged _,
      bare_denied pre.ctorSlot _⟩
  | prototypeObject =>
    exact ⟨_,_,.prototypeObject (HasSlot.read pre.first) (HasSlot.read pre.second),
      World.unchanged _,bare_denied pre.prototypeSlot _⟩
  | instanceValue p =>
    rw [Receiver.invalid,Bool.and_eq_true] at ok
    obtain ⟨i,t,run,pres⟩ := constructed r w ok.1
    refine ⟨_,_,.instanceValue run,pres,?_⟩
    obtain ⟨payload,_,valid,_,made⟩ := run
    cases gate : s.gate with
    | unconditional => rfl
    | require f =>
      have different := ok.2
      rw [gate,unaccepted,decide_eq_true_eq] at different
      exact made.2.2.2.2.2.1 f (fun eq => different (valid.2.2.1.symm.trans eq.symm))

def FailedBeforeBody (w : World S) (s : Site) (v : V) (args : List V) : Prop :=
  ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots s.gate v args w.heap k = some (.typeError,w.heap)

inductive Attempts (r : Realm) (s : Site) (a : Option Argument) (args : List V) :
    World S → List Receiver → World S → Prop where
  | nil {start} : Attempts r s a args start [] start
  | next {start mid final x xs self} : ReceiverStep r s start x self mid →
      Loaded mid a args → FailedBeforeBody mid s self args →
      Attempts r s a args mid xs final → Attempts r s a args start (x::xs) final

theorem attempts {a : Option Argument} {args : List V} {xs : List Receiver}
    (pre : Bare r s w) (load : Remains w a args)
    (ok : xs.all (Receiver.invalid s.gate) = true) :
    ∃ t, Attempts r s a args w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,t,step,pres,bad⟩ := receiver pre ok.1
    have later : Remains t a args := fun u ext => load u (World.append pres ext)
    obtain ⟨u,rest,kept⟩ := ih (pre.preserved pres) later ok.2
    exact ⟨u,.next step (load t pres) (fun _ k => rejected bad args t.heap k) rest,
      World.append pres kept⟩

end JsProof.Test262.TemporalBrand
