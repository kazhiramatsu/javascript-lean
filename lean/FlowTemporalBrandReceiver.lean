import FlowTemporalBrandArgs

/-!
Evaluate each receiver in the preceding state. Symbol creation advances
the symbol counter. Plain objects have no brand, while constructor calls
retain the concrete payload and select the corresponding prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

variable {x : Receiver} {args : List V}

def receiver (r : TemporalBrand.Realm) (s : Site) : Receiver → Code S V
  | .scalar d => .done (.primitive d)
  | .symbol =>
    .read fun w => .write {w with symbol := w.symbol + 1} (.done (.symbol w.symbol))
  | .plain =>
    (allocate {prototype := some r.objectProto}).bind fun i => .done (.object i)
  | .constructorObject => load r.root (key s.owner.name)
  | .prototypeObject =>
    seq (slot r.root (key s.owner.name) (.object r.ctor))
      (load r.ctor (key "prototype"))
  | .instanceValue input => construct r input

theorem receiver_iff (bare : Bare r s w) :
    Runs sys (receiver r s x) w v t ↔ ReceiverStep r s w x v t := by
  constructor
  · intro ran
    cases x with
    | scalar => cases ran; exact .scalar
    | symbol =>
      cases Runs.write_iff.mp (Runs.read_iff.mp ran)
      exact .symbol
    | plain =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .plain
    | constructorObject =>
      have hit := HasSlot.read bare.first
      obtain ⟨rfl,rfl⟩ := deterministic ran (loaded hit)
      exact .constructorObject hit
    | prototypeObject =>
      have a := HasSlot.read bare.first
      have b := HasSlot.read bare.second
      obtain ⟨rfl,rfl⟩ := deterministic ran (Runs.bind (slot_ok a) (loaded b))
      exact .prototypeObject a b
    | instanceValue =>
      obtain ⟨_,rfl,made⟩ := construct_iff.mp ran
      exact .instanceValue made
  · intro step
    cases step with
    | scalar => exact .done
    | symbol => exact .read (.write .done)
    | plain => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done
    | constructorObject hit => exact loaded hit
    | prototypeObject a b => exact Runs.bind (slot_ok a) (loaded b)
    | instanceValue made => exact construct_iff.mpr ⟨_,rfl,made⟩

theorem receiver_preserves (got : ReceiverStep r s w x v t) : w.extendsHeap t := by
  cases got with
  | scalar | constructorObject | prototypeObject => exact World.unchanged _
  | symbol => exact ⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩
  | plain => exact World.push_preserves _ _ _
  | instanceValue made =>
    obtain ⟨_,_,_,_,proof⟩ := made
    exact proof.2.2.2.2.2.2

def reject (s : Site) (v : V) : Code S Unit :=
  .read fun w => ensure (!s.gate.allows w.slots v)

theorem reject_iff : Runs sys (reject s v) w () t ↔
    FailedBeforeBody w s v args ∧ w = t := by
  rw [reject,Runs.read_iff,ensure_iff,Bool.not_eq_true']
  exact and_congr_left fun _ =>
    ⟨fun denied _ k => rejected denied args w.heap k,
     fun all => (rejected_iff (A := Unit) _ _).mp (all Unit)⟩

theorem unaccepted (got : ReceiverStep r s w x v t)
    (denied : FailedBeforeBody t s v args) : x.invalid s.gate = true := by
  cases got with
  | instanceValue made =>
    obtain ⟨payload,eval,valid,_,actual⟩ := made
    rw [Receiver.invalid,Bool.and_eq_true]
    refine ⟨by rw [eval]; rfl,?_⟩
    have blocked := (rejected_iff (A := Unit) _ _).mp (denied Unit)
    cases gate : s.gate with
    | unconditional => rfl
    | require f =>
      rw [TemporalBrand.unaccepted,decide_eq_true_eq]
      intro eq
      have same : payload.family = f := valid.2.2.1.trans eq
      rw [gate,Gate.allows,carries,← same,actual.2.2.2.2.1] at blocked
      cases blocked
  | _ => rfl

end JsProof.Test262.TemporalBrandComposition
