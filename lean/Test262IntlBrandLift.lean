import Test262IntlBrandLoop

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

/- Allow arbitrary initialization information for all other identities.
   Fresh objects have no Intl slot. The same restriction applies to
   the constructor and to %Intl.X.prototype% itself. -/
structure Compatible (s : Site) (slots : Intl.Slots) : Prop where
  ctor : slots r.ctor s.owner = false
  holder : slots r.holder s.owner = false
  newObjects : ∀ i, first s ≤ i → slots i s.owner = false

theorem compatible (s : Site) : Compatible s empty := ⟨rfl,rfl,fun _ _ => rfl⟩

variable {s : Site} {slots : Intl.Slots} {xs : List Input} {h t : Store} {years : Bool}

theorem advance (x : Input) (h : Store) :
    h.nodes.length ≤ (x.evaluate h).2.nodes.length := by
  cases x <;> first | exact Nat.le_refl _ | simp [Input.evaluate,Heap.allocate]

theorem extend (b : Bool) (h : Store) :
    h.nodes.length ≤ (args b h).2.nodes.length := by
  cases b <;> first | exact Nat.le_refl _ | simp [args,Heap.allocate]

theorem receiver (ok : Compatible s slots) (start : first s ≤ h.nodes.length) (x : Input) :
    Intl.initialized slots s.owner (x.evaluate h).1 = false := by
  cases x with
  | object => exact ok.newObjects _ start
  | constructor => exact ok.ctor
  | prototype => exact ok.holder
  | _ => rfl

theorem Sequence.lift (ok : Sequence s years empty xs h t)
    (start : first s ≤ h.nodes.length) (valid : Compatible s slots) :
    Sequence s years slots xs h t := by
  induction ok with
  | nil => exact .nil
  | @step self u a v h t xs x load use ev arg _ _ ih =>
    have bad := receiver valid start x
    have size := advance x h
    have size' := extend years u
    rw [ev] at bad size
    rw [arg] at size'
    exact .step load use ev arg (Intl.reject bad) (ih (Nat.le_trans start (Nat.le_trans size size')))

theorem member {x : V} (valid : Compatible s slots) (mem : x ∈ cells s) :
    Intl.initialized slots s.owner x = false := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e <;> subst x
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact valid.newObjects _ (Nat.le_succ _)
  · exact valid.holder

theorem liftWalk {vs w z} (ok : ArrayBody.Walk layout (action s empty) vs w z)
    (valid : Compatible s slots) (part : ∀ x ∈ vs, x ∈ cells s) :
    ArrayBody.Walk layout (action s slots) vs w z := by
  induction ok with
  | done step stop => exact .done step stop
  | next step active called _ ih =>
    refine .next step active ?_ (ih (fun x mem => part x (List.mem_cons_of_mem _ mem)))
    rw [action,member valid (part _ (List.mem_cons_self ..))]
    rw [action,noSlot] at called
    exact called

end JsProof.Test262.IntlBrand
