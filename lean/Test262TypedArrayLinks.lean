import Test262TypedArrayStates

/-! Verify the full initial method table once. The execution model
may dispatch by route after reading the same method at its concrete
prototype, always retaining the original receiver. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

namespace JsProof.Test262.TypedArrayStates
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayInstances

private def installed (e : Entry) : Bool :=
  if e.site = .prototype then
    decide (field .prototype (.named e.key) = none ∧
      shared .prototype (.named e.key) = some (.data (.object e.id) true false true))
  else true

private theorem allInstalled : entries.all installed = true := by rfl

theorem method_link {name : String} {e : Entry} (found : resolve .prototype name = some e) :
    field .prototype (.named name) = none ∧
    shared .prototype (.named name) = some (.data (.object e.id) true false true) := by
  obtain ⟨member,site,rfl⟩ := resolve_sound found
  have yes := (Values.checked_all _ _).mp allInstalled e member
  rw [installed,ite_eq_left site,decide_eq_true_eq] at yes
  exact yes

theorem invoke_route {site : Site} {name : String} {e : Entry}
    (found : resolve site name = some e) (h : Store) (args : List V) :
    TypedArrayBrands.call h (.object e.id) target args = enter h target args e.route := by
  rw [TypedArrayBrands.call,(method_flags h found).1]
  dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
  rw [method_node h found];rfl

theorem inherited_method {name : String} {e : Entry}
    (found : resolve .prototype name = some e) (l : Layout) (cap : Capacity) (args : List V) :
    let h := projection l.kind .prototype (.named name)
    let k := TypedArrayProperties.propertyKey (.named name)
    (∀ callbacks : Calls Unit, Get callbacks h (address .prototype l.kind) k target 2
      (.normal (.object e.id),h)) ∧
    TypedArrayBrands.call (l.store cap) (.object e.id) target args =
      enter (l.store cap) target args e.route := by
  obtain ⟨missing,shared⟩ := method_link found
  exact ⟨fun _ => ⟨_,inherited missing shared l.kind,.data⟩,invoke_route found _ _⟩

theorem inherited_getter {l : Layout} {cap : Capacity} {g : Getter} {result : Observation}
    (ok : enter (l.store cap) target [] g.entry.route = some result) :
    let h := projection l.kind .prototype g.key
    let k := TypedArrayProperties.propertyKey g.key
    ∀ fallback : Calls Unit,
      Get (TypedArrayInstances.dispatch (l.store cap) fallback) h (address .prototype l.kind) k
        target 2 (result.completion,h) := by
  intro h _ fallback
  have run : TypedArrayInstances.dispatch (l.store cap) fallback g.entry.id target [] h =
      (result.completion,h) := by
    rw [TypedArrayInstances.dispatch,invoke_route g.located,ok]
  exact ⟨_,inherited g.descriptor.1 g.descriptor.2 l.kind,run ▸ Read.getter⟩

theorem stable_intrinsics (l : Layout) (cap : Capacity) {e : Entry}
    (member : e ∈ entries) :
    (l.store cap).node e.id = some (.method e) ∧ e.id < bufferId := by
  refine ⟨method_node _ (entry_stable member).1,?_⟩
  have before : e.id < cutoff := Nat.add_lt_add_right (slot_lt member) 3
  exact Nat.lt_of_lt_of_le before (by decide)

end JsProof.Test262.TypedArrayStates
