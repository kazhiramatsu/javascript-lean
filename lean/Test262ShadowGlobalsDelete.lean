import ObjectDelete
import Test262GlobalVisibilityStart

/-!
TC39 ShadowRealm §3.6.2 and ECMA-262 §§10.1.10 and 19. Descriptor
materialization does not read values through accessors. The projection to
string keys is independent of initial enumeration order, extra configurable
properties, and the number of fresh descriptor objects. The global is retained
in a lexical binding throughout, even after deleting its self-reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

def free (s : Text) : Bool :=
  decide (s ≠ ascii "undefined") && decide (s ≠ ascii "Infinity") && decide (s ≠ ascii "NaN")

def early (s : Text) : Bool := free s && decide (s ≠ ascii "globalThis")

def Policy (o : Object) :=
  ∀ s d, free s = true → o.own (.string s) = some d → d.configurable = true

def missed (o : Object) (s : Text) :=
  free s && (o.own (.string s)).any (fun d => !d.configurable)

theorem first_filter (legal : Policy o) (names : List Text) :
    names.filter (missed o) = [] := by
  induction names with
  | nil => rfl
  | cons k ks ih =>
    have skip : missed o k = false := by
      unfold missed
      cases f : free k with
      | false => rfl
      | true =>
        cases own : o.own (.string k) with
        | none => rfl
        | some d =>
          change (!d.configurable) = false
          rw [legal k d f own]; rfl
    rw [List.filter_cons,skip]
    exact ih

variable {S : Type} {h t : Heap S} {id : ObjectId} {o : Object}

/-- The snapshot of own descriptor names is filtered before the final
delete of globalThis. An unchanged symbol key can never enter this list. -/
def order (names : List Text) :=
  names.filter early ++ [ascii "globalThis"]

inductive Clears (id : ObjectId) : List Text → Heap S → Heap S → Prop where
  | nil {h : Heap S} : Clears id [] h h
  | step {k : Text} {h m : Heap S} {obj : Object} {ks : List Text} {t : Heap S} : free k = true → Deletion.remove h id (.string k) = some (.normal true,m) →
      m.node id = some obj → obj.own (.string k) = none → Clears id ks m t →
      Clears id (k::ks) h t

theorem free_order (xs : List Text) : ∀ k ∈ order xs, free k = true := by
  induction xs with
  | nil =>
    intro k hit
    cases hit with
    | head => rfl
    | tail _ miss => cases miss
  | cons x xs ih =>
    unfold order
    rw [List.filter_cons]
    cases e : early x with
    | false => exact ih
    | true =>
      intro k hit
      change k ∈ x :: order xs at hit
      cases hit with
      | head => exact (Bool.and_eq_true _ _ |>.mp e).1
      | tail _ tail => exact ih k tail

theorem clear_one (legal : Policy o) (seen : h.node id = some o) (eligible : free k = true) :
    ∃ t q, Deletion.remove h id (.string k) = some (.normal true,t) ∧
      t.node id = some q ∧ q.own (.string k) = none ∧ Policy q := by
  cases own : o.own (.string k) with
  | none => exact ⟨h,o,Deletion.remove_iff.mpr (.missing seen own),seen,own,legal⟩
  | some d =>
    refine ⟨_,_,Deletion.remove_iff.mpr (.erase seen own (legal k d eligible own)),
      Heap.node_setNode seen _,Object.own_erase ..,?_⟩
    intro s v valid slot
    by_cases eq : Key.string s = .string k
    · rw [eq,Object.own_erase] at slot
      cases slot
    · rw [Object.own_erase_other _ eq] at slot
      exact legal s v valid slot

theorem clears (legal : Policy o) (seen : h.node id = some o)
    (keys : ∀ k ∈ ks, free k = true) : ∃ t, Clears id ks h t := by
  induction ks generalizing h o with
  | nil => exact ⟨_,.nil⟩
  | cons k ks ih =>
    have valid := keys k (.head _)
    obtain ⟨m,q,action,next,absent,policy⟩ := clear_one legal seen valid
    obtain ⟨t,tail⟩ := ih policy next (fun k hit => keys k (.tail _ hit))
    exact ⟨_,.step valid action next absent tail⟩

theorem member_or_fresh (k : Text) (xs : List Text) :
    k ∈ xs ∨ (∀ y ∈ xs, Key.string k ≠ .string y) := by
  induction xs with
  | nil => exact .inr fun _ miss => by cases miss
  | cons x xs ih =>
    by_cases eq : k = x
    · cases eq; exact .inl (.head _)
    cases ih with
    | inl found => exact .inl (.tail _ found)
    | inr rest =>
      right
      intro y hit e
      cases e
      cases hit with
      | head => exact eq rfl
      | tail _ found => exact rest _ found rfl

theorem Clears.finalState (run : Clears id ks h t) (seen : h.node id = some o) :
    ∃ q, t.node id = some q ∧
      (∀ k ∈ ks, q.own (.string k) = none) ∧
      (∀ key, (∀ k ∈ ks, key ≠ .string k) → q.own key = o.own key) := by
  induction run generalizing o with
  | nil => exact ⟨_,seen,fun _ hit => (by cases hit),fun _ _ => rfl⟩
  | @step k _ m _ ks _ _ action next gone _ ih =>
    obtain ⟨before,after,atH,atM,_,_,_,frame⟩ := (Deletion.remove_iff.mp action).gone
    rw [seen] at atH; cases atH
    rw [next] at atM; cases atM
    obtain ⟨q,endState,deleted,other⟩ := ih next
    refine ⟨q,endState,?_,?_⟩
    · intro x hit
      cases hit with
      | head =>
        have reset : (∀ y ∈ ks, Key.string k ≠ .string y) → q.own (.string k) = none :=
          fun ne => Eq.trans (other _ ne) gone
        exact (member_or_fresh k ks).elim (deleted k) reset
      | tail _ hit => exact deleted _ hit
    · intro key ne
      exact Eq.trans (other key (fun y hit => ne y (.tail _ hit))) (frame _ (ne k (.head _)))

theorem config_result (legal : Policy o) (seen : h.node id = some o) (names : List Text) :
    names.filter (missed o) = [] ∧ ∃ t, Clears id (order names) h t :=
  ⟨first_filter legal names, clears legal seen (free_order names)⟩

end JsProof.Test262.ShadowGlobals
