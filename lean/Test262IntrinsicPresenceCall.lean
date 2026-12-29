import Test262IntrinsicPresenceState

/-! For arbitrary heaps only the observed slot and its shape enter the
answer. Property lookup never invokes that slot's getter. A concrete
projection witnesses both the inherited method and the receiver slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntrinsicPresence
open Objects
open IntrinsicOwn (Address Shape Origin)
open GeneratorMeta (str flag)

def Called {S : Type} (p : Program) (ops : Conversion.Operations S)
    (sym : SymbolId) (vis : OwnCheck.Probe.Visible) (s : Heap S) (i : ObjectId) : Prop :=
  OwnCheck.Probe.Checked ops sym vis p.api (.object i) (str p.site.property) s
    (.normal (flag p.expected),s)

def Stable (p : Program) (src : Origin) : Prop :=
  ∀ {S : Type} (ops : Conversion.Operations S) (sym : SymbolId) (vis : OwnCheck.Probe.Visible)
    (s : Heap S) (i : ObjectId) (o : Object) (d : Descriptor),
      vis i p.site.key = true → s.node i = some o → o.own p.site.key = some d →
      src.shape.Matches d → Called p ops sym vis s i

theorem stable {p : Program} {src : Origin}
    (ok : OwnCheck.Probe.answer p.api (some src.shape.sample) = p.expected) :
    Stable p src := by
  intro S ops sym vis h i o d shown read own shape
  have cast : OwnCheck.Probe.Keyed ops sym h (str p.site.property) (.normal p.site.key,h) :=
    OwnCheck.Probe.toKey_iff.mp rfl
  have run := OwnCheck.Probe.object_result (api := p.api) shown cast read
  rw [own,shape_agrees p.api shape,ok] at run
  exact run

def Projected (p : Program) (d : Descriptor) : Prop :=
  Inherited p (state p.site d) ∧
    Called p OwnCheck.ops OwnCheck.toPrimitive OwnCheck.visible (state p.site d) receiver

theorem projected {p : Program} {src : Origin}
    (valid : Stable p src) (other : GeneratorMeta.key p.api.name ≠ p.site.key)
    {d : Descriptor} (same : src.shape.Matches d) : Projected p d := by
  have held := stored p.site d
  exact ⟨inherited d other,valid _ _ _ _ _ _ _ rfl held.1 held.2 same⟩

def Verified (p : Program) : Prop :=
  directOwner p.site.owner = true ∧
  ∃ src, IntrinsicOwn.lookup p.site = some src ∧ Stable p src ∧
    Projected p src.shape.sample ∧ ∀ d, src.shape.Matches d → Projected p d

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨ready,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨domain,disjoint⟩ := Bool.and_eq_true_iff.mp ready
  cases found : IntrinsicOwn.lookup p.site with
  | none => rw [found] at ok; cases ok
  | some src =>
    rw [found] at ok
    have valid : Stable p src := stable (of_decide_eq_true ok)
    have seen := of_decide_eq_true disjoint
    exact ⟨domain,src,found,valid,projected valid seen (Shape.sample_matches _),
      fun _ same => projected valid seen same⟩

end JsProof.Test262.IntrinsicPresence
