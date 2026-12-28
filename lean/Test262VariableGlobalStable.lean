import Test262VariableGlobalEnumerate

/-!
Updates to the cursor and the flag change the payload alone. Preserve every for-in step before relating this live iteration to an ordinary still walk on any ambient global prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open Objects
open Values (Text)
open Objects.ForIn (start Walk still Cursor step step_iff choose)
open GeneratorMeta (unpack Store)

theorem writable_iff {g : Object} {x} :
    writable g x = true ↔ ∃ v, g.own x = some (attributes v) := by
  constructor
  · intro ok
    rw [writable] at ok
    generalize g.own x = prop at ok ⊢
    cases prop with
    | none => cases ok
    | some d =>
      cases d with
      | accessor => cases ok
      | data v w e c =>
        cases w <;> cases e <;> cases c <;> first | exact ⟨v,rfl⟩ | cases ok
  · rintro ⟨v,hit⟩
    rw [writable,hit]
    rfl

theorem choose_same (c : Cursor) (ks : List Text)
    {g : Object} {x v} (had : g.own x = some (attributes v)) (next) :
    choose c (g.put x (attributes next)) ks = choose c g ks := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    rw [choose,choose]
    by_cases eq : Key.string k = x
    · subst x
      rw [Object.own_put,had]
      rfl
    · rw [Object.own_put_other _ eq]

def scan (c : Cursor) (g : Object) := choose c g (c.keys g)

theorem replace_same (c : Cursor) {g : Object} {x v}
    (had : g.own x = some (attributes v)) (next) :
    scan c (g.put x (attributes next)) = scan c g := by
  have same : (g.put x (attributes next)).creationOrder = g.creationOrder := by
    rw [Object.creationOrder_put,had]; rfl
  unfold scan Cursor.keys Objects.ForIn.names Object.ownKeys
  rw [same]
  exact choose_same c _ had next

theorem changes (c : Cursor) {g} (binding : writable g cursor = true)
    (active : writable g marker = true) (target k) :
    scan c (changed target k g) = scan c g := by
  obtain ⟨v,loop⟩ := writable_iff.mp binding
  obtain ⟨_,hit⟩ := writable_iff.mp active
  rw [changed]
  dsimp only
  split
  · have kept := (Object.own_put_other g (show marker ≠ cursor from by decide)
      (attributes (.primitive (.text k)))).trans hit
    rw [replace_same c kept,replace_same c loop]
  · exact replace_same c loop _

theorem stable {h t k x} (effect : visit x k h = some t) (c : Cursor) :
    step t c = step h c := by
  obtain ⟨g,node,effect⟩ := unpack effect
  obtain ⟨_,accepted,effect⟩ := unpack effect
  cases effect
  have both := ScopeEval.allowed accepted
  rw [Bool.and_eq_true] at both
  cases base : c.base with
  | none => rw [step,step,base]
  | some i =>
    by_cases same : i = 0
    · subst i
      rw [Objects.ForIn.step_ready base (Heap.node_setNode node _),
        Objects.ForIn.step_ready base node]
      exact congrArg some (changes c both.1 both.2 x k)
    · rw [step,step,base]
      dsimp only
      rw [Heap.node_setNode_other h same]

theorem fixed_view {x h c ks t} (loop : Walk (visit x) h c ks t) (s : Store)
    (same : ∀ c, step h c = step s c) : Walk still s c ks s := by
  induction loop with
  | done finish => exact .done (step_iff.mp ((same _).symm.trans finish.run))
  | skip move _ ih => exact .skip (step_iff.mp ((same _).symm.trans move.run)) (ih same)
  | emit move touch _ ih =>
    exact .emit (step_iff.mp ((same _).symm.trans move.run)) rfl
      (ih (fun q => (stable touch q).trans (same q)))

theorem ambient_marked {h t : Store} {g x ks v}
    (node : h.node 0 = some g) (own : g.own (.string x) = some (attributes v))
    (loop : Walk (visit x) h (start 0) ks t) :
    ks.Nodup ∧ x ∈ ks ∧ ForInGuard.count g x ks = 1 ∧ Marked t := by
  have fixed := fixed_view loop h (fun _ => rfl)
  have hit := ((fixed.exact 0).2.2 x).mpr ((Objects.ForIn.own_visible node own).mpr rfl)
  exact ⟨loop.once,hit,ambient_once node fixed own,preserved loop (.inl hit)⟩

end JsProof.Test262.VariableGlobal
