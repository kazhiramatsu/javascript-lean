import FlowTemporalInfinityRetag

/-!
Every successful original script on a checked program admits every
final symbol supply. This is a statement about the projection in the
proof relation and does not describe extra JavaScript effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
variable {S : Type} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

theorem nonempty_choices (ok : Checked p) : p.variants.isEmpty = false := by
  have fit := ok.fits
  rw [Program.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  rw [Program.variants,fit.2]
  cases h : p.overflow <;> rfl

theorem legacy_retag (ok : Checked p) (run : Executed strict r sym p w t) (n : Nat) :
    Executed strict r sym p w (retag t n) := by
  obtain ⟨i,j,u,set,ctx,each,later⟩ := run
  refine ⟨i,j,u,set,ctx,?_,later⟩
  refine each_retag (fun sign => ?_) rfl each n
  unfold Keys
  refine loop_retag (fun k => ?_) ok.many
  unfold Choices
  exact loop_retag (fun _ => batch_retag) (nonempty_choices ok)

theorem legacy_not_unique (ok : Checked p) (run : Executed strict r sym p w t) :
    ∃ u, Executed strict r sym p w u ∧ u ≠ t ∧ u.heap = t.heap ∧ u.internal = t.internal :=
  ⟨_,legacy_retag ok run (t.symbol+1),retag_distinct t,rfl,rfl⟩

theorem legacy_changes_supply (ok : Checked p) (run : Executed strict r sym p w t) :
    ∃ u, Executed strict r sym p w u ∧ u.symbol ≠ w.symbol ∧ u.heap = t.heap :=
  ⟨_,legacy_retag ok run (w.symbol+1),Nat.succ_ne_self _,rfl⟩

theorem concrete_nonunique (proof : Verified strict p) :
    ∃ r sym, ∃ w t u : World Unit, Initial r sym p w ∧ Executed strict r sym p w t ∧
      Executed strict r sym p w u ∧ u ≠ t ∧ u.heap = t.heap := by
  obtain ⟨_,_,_,_,init,run⟩ := TemporalInfinity.realized proof
  obtain ⟨_,other,ne,same,_⟩ := legacy_not_unique proof.1 run
  exact ⟨_,_,_,_,_,init,run,other,ne,same⟩

end JsProof.Test262.TemporalInfinityComposition
