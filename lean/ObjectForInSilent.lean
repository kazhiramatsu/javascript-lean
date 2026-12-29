import ObjectForInTotal

/-!
An ordinary projection with no enumerable string along the entire
prototype chain terminates with zero visits. Even a loop body that
would throw on its first iteration is never invoked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ForIn
open Values

variable {S : Type} {h : Heap S}
  {c : Cursor} {m : Option ObjectId}

inductive Silent (h : Heap S) : Option ObjectId → Prop
  | stop : Silent h none
  | link : h.node i = some o →
      (∀ k d, o.own (.string k) = some d → d.enumerable = false) →
      Silent h o.prototype → Silent h (some i)

variable {i : ObjectId}

theorem Silent.terminates (quiet : Silent h m) : ∃ cost, From h m cost := by
  induction quiet with
  | stop => exact ⟨1,fun _ _ enough => ForIn.stop rfl enough⟩
  | link node _ _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨_,from_node node p⟩

theorem Silent.hidden (quiet : Silent h m) (k : Text) : ¬Visible h m k := by
  induction quiet with
  | stop => rintro ⟨_,_,_,_,impossible,_⟩;cases impossible
  | @link i o node invisible _ ih =>
    cases found : o.own (.string k) with
    | none => exact fun hit => ih ((parent_visible node found).mp hit)
    | some d =>
      intro hit
      have eq := ((own_visible node found).mp hit).symm.trans (invisible k d found)
      cases eq

theorem Walk.empty_body {body : Body S} {xs : List Text} {t : Heap S}
    (trace : Walk still h c xs t) (empty : xs = []) : Walk body h c [] t := by
  induction trace with
  | done step => exact .done step
  | skip step _ ih => exact .skip step (ih empty)
  | emit => cases empty

theorem Silent.no_visits (quiet : Silent h (some i)) (body : Body S) :
    Walk body h (start i) [] h := by
  obtain ⟨n,terminates⟩ := quiet.terminates
  obtain ⟨ks,ran⟩ := terminates [] n (Nat.le_refl _)
  have trace : Walk still h (start i) ks h := sound ran
  apply trace.empty_body
  cases ks with
  | nil => rfl
  | cons k xs => exact False.elim (quiet.hidden k (((trace.exact i).2.2 k).mp (.head _)))

theorem Silent.only (quiet : Silent h (some i)) {body : Body S} {xs : List Text} {t : Heap S}
    (trace : Walk body h (start i) xs t) : xs = [] ∧ t = h :=
  trace.deterministic (quiet.no_visits body)

end JsProof.Objects.ForIn
