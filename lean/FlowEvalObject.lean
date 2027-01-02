import FlowEvalTransfer

/-!
Projection of ordinary global property operations shared by eval
fragments. A missing property can be created by Put on an extensible
object. A Set that requires a binding must first pass a separate Read.
Existing attributes survive assignment. Accessors are unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalObject
open Flow.Linear Objects
open GeneratorMeta (V key)
open AnnexEvalComposition (Trace)
variable {g t : Object} {k : Key} {v : V} {del : Bool}


def put (k : Key) (v : V) : Code Object Unit :=
  .read fun g =>
    match g.own k with
    | some (.data _ true e c) => .write (g.put k (.data v true e c)) (.done ())
    | none => insist g.extensible (.write (g.put k (.fresh v)) (.done ()))
    | _ => .blocked "not a writable data cell"

theorem put_eq (k : Key) (v : V) (g : Object) :
    store (put k v) g = LexicalDynamic.put g k v := by
  rw [put,store_read,LexicalDynamic.put]
  cases g.own k with
  | none => cases g.extensible <;> rfl
  | some d =>
    cases d with
    | data _ w _ _ => cases w <;> rfl
    | accessor => rfl

theorem put_iff : Trace (put k v) g () t ↔ LexicalDynamic.put g k v = some t := by
  rw [Trace,store_trace,put_eq]

theorem writable {w : V} {e c : Bool} (before : g.own k = some (.data w true e c)) :
    ∃ t, Trace (put k v) g () t ∧ t.own k = some (.data v true e c) ∧
      ∀ q, q ≠ k → t.own q = g.own q := by
  obtain ⟨_,go,rest⟩ := LexicalDynamic.assign_preserves before v
  exact ⟨_,put_iff.mpr go,rest⟩

theorem created (none : g.own k = .none) (can : g.extensible = true) :
    ∃ t, Trace (put k v) g () t ∧ t.own k = some (.fresh v) ∧
      ∀ q, q ≠ k → t.own q = g.own q := by
  obtain ⟨_,go,rest⟩ := LexicalDynamic.assign_new none can v
  exact ⟨_,put_iff.mpr go,rest⟩

def value (k : Key) : Code Object V :=
  .read fun g => match g.own k with
    | some (.data v ..) => .done v
    | _ => .blocked "no data binding"

theorem value_iff : Trace (value k) g v t ↔
    (∃ w e c, g.own k = some (.data v w e c)) ∧ t = g := by
  rw [Trace,trace_iff,value,effect]
  cases g.own k with
  | none => exact ⟨fun h => (nomatch h),fun ⟨⟨_,_,_,e⟩,_⟩ => nomatch e⟩
  | some d =>
    cases d with
    | accessor => exact ⟨fun h => (nomatch h),fun ⟨⟨_,_,_,e⟩,_⟩ => nomatch e⟩
    | data a w e c =>
      constructor
      · intro h
        cases h
        exact ⟨⟨_,_,_,rfl⟩,rfl⟩
      · rintro ⟨⟨_,_,_,eq⟩,rfl⟩
        cases eq
        rfl

end JsProof.Test262.EvalObject
