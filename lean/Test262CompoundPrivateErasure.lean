import Test262CompoundPrivate

/-!
An implementation may substitute any operation that returns a
primitive normally without observable effects on this call. In
particular the proof has no dependency on digits chosen for a
Number power, or on which permitted spelling a host gives a method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

abbrev Operation := HeapState → Binary → V → V → Option (Outcome Memory V)

def withOperation (p : Program) (a : Address) (operation : Operation) :=
  {p.actions a .undef with apply := operation}

theorem replace_erased {p : Program} {a : Address} {h t : HeapState}
    {op : Binary} {old : V} {rhs : Datum} {out : Outcome Memory V}
    (kind : p.op = .binary op) (arg : p.arg = .literal rhs)
    (got : read h a = some (.normal old,t))
    (arbitrary : binary t a op old (.primitive rhs) = some .arbitrary)
    (ok : p.evaluate a h = some out) :
    out = (.typeError,t) ∧ blocked t a = true ∧
      ∀ (real : Operation) (value : Datum),
        real t op old (.primitive rhs) = some (.normal (.primitive value),t) →
        Objects.Compound.run (withOperation p a real) p.op h = some out := by
  rw [Program.evaluate,got,kind,arg] at ok
  change (do
    let branch ← binary t a op old (.primitive rhs)
    store p t a branch) = _ at ok
  rw [arbitrary] at ok
  obtain ⟨no,err,each⟩ := erased_result
    (show store p t a .arbitrary = some out from ok)
  refine ⟨err,no,?_⟩
  intro real value returns
  rw [kind,err]
  apply Objects.Compound.write_failed (left := a) (r := a) (old := old)
    (arg := .primitive rhs) (value := .primitive value) (t := h) (u := t) (s := t)
    (w := t)
  · rfl
  · exact read_ref got
  · change some (p.arg.eval t) = _
    rw [arg]; rfl
  · exact returns
  · exact each value

theorem rejection_only {p : Program} {a : Address} {h t : HeapState}
    (ok : p.verify a (.typeError,h) = some t) : p.expect = .throws ∧ h = t := by
  unfold Program.verify at ok
  cases expect : p.expect <;> rw [expect] at ok <;> cases ok
  exact ⟨rfl,rfl⟩

end JsProof.Test262.CompoundPrivate
