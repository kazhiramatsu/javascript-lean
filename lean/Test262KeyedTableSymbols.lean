import Test262KeyedTableInput

/-!
CanBeHeldWeakly observes whether an identity was interned. A description
does not identify a fresh symbol. Well-known symbols are globally shared
yet absent from the global symbol registry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

variable {s t : State} {b : Brand} {d : Text} {desc : Option Text} {i : SymbolId}

theorem interned (made : value s (.intern d) = some (.symbol i,t)) :
    t.reg i = true ∧ value t (.intern d) = some (.symbol i,t) := by
  cases made
  constructor
  · change (Symbols.keyFor (Symbols.intern d s.symbols).2 (Symbols.intern d s.symbols).1).isSome = true
    rw [Symbols.key_recovers];rfl
  · exact congrArg (fun r : SymbolId × Symbols.Pool => some (Value.symbol r.1,{s with symbols := r.2}))
      (Symbols.intern_twice d s.symbols)

theorem interned_invalid (made : value s (.intern d) = some (.symbol i,t))
    (weak : b.weak = true) : Keyed.keyFor t.reg b (.symbol i) = none := by
  rw [Keyed.keyFor,Keyed.allowed,weak,Keyed.eligible,(interned made).1]
  rfl

theorem local_valid (made : value s (.symbol desc) = some (.symbol i,t))
    (weak : b.weak = true) : Keyed.keyFor t.reg b (.symbol i) = some (.symbol i) := by
  apply (Keyed.weak_key weak).mpr
  cases made
  refine ⟨?_,rfl⟩
  unfold Keyed.eligible State.reg Symbols.keyFor
  dsimp only
  rw [Symbols.atId,ite_eq_left rfl]
  rfl

theorem fresh_distinct (made : value s (.symbol desc) = some (.symbol i,t))
    {next : SymbolId} {u : State}
    (again : value t (.symbol desc) = some (.symbol next,u)) : i ≠ next := by
  cases made
  cases again
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem well_known_valid (weak : b.weak = true) (c : Symbols.Constant) :
    Keyed.keyFor s.reg b (.symbol c.id) = some (.symbol c.id) := by
  apply (Keyed.weak_key weak).mpr
  refine ⟨?_,rfl⟩
  unfold Keyed.eligible State.reg
  rw [Symbols.well_known_miss]
  rfl

theorem live_local (h : Symbols.Pool) {i : SymbolId} (old : i < Symbols.next h)
    (cell : Symbols.Cell) :
    Symbols.keyFor (cell::h) i = Symbols.keyFor h i := by
  unfold Symbols.keyFor
  rw [Symbols.atId,ite_eq_right (Nat.ne_of_lt old)]

theorem live_registered (h : Symbols.Pool) {i : SymbolId} (old : i < Symbols.next h) (key : Text) :
    Symbols.keyFor (Symbols.intern key h).2 i = Symbols.keyFor h i := by
  unfold Symbols.intern Symbols.reserve
  split
  · rfl
  · exact live_local h old _
end JsProof.Test262.KeyedTable
