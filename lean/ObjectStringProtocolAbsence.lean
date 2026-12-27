import ObjectStringDispatchLaws

/-! ECMA-262 (2025) §§7.2.6 and 7.3.10. The primitive path through
GetMethod can complete normally without invoking any function. Compare
TC39#3009 on that same input, retaining both actual heap outcomes. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol

variable {S : Type} {h t : Heap S} {ops : Ops S} {a : Input}

theorem absent_primitive (recv : nullish a.receiver = false)
    (prim : Primitive a.pattern) (defined : nullish a.pattern = false)
    (read : ops.primitiveGet h a.pattern (key ops a) = some (.normal .undef,t)) :
    Executed .es2025 ops a h (.normal none,t) ∧
      Executed .tc39_3009 ops a h (.normal none,h) := by
  constructor
  · apply run_iff.mp
    rw [earlier recv prim defined,read]
    rfl
  · exact run_iff.mp (later recv prim ops h)

def Extends (h t : Heap S) : Prop := ∀ j old, h.node j = some old → t.node j = some old

theorem Extends.trans (left : Extends h t) (right : Extends t u) : Extends h u :=
  fun i old hit => right i old (left i old hit)

theorem Extends.preserves (more : Extends h t) (found : Search h i k n result) :
    Search t i k n result := by
  induction found with
  | own hit desc => exact .own (more _ _ hit) desc
  | missing hit miss last => exact .missing (more _ _ hit) miss last
  | parent hit miss proto _ ih => exact .parent (more _ _ hit) miss proto ih

theorem different_key (own : h.node i = some o) (present : o.own aKey = some d)
    (absent : Search h i other n none) : aKey ≠ other := by
  intro conflict
  subst other
  have hit : Search h i aKey 1 (some ⟨i,d⟩) := .own own present
  cases hit.deterministic absent

end JsProof.Objects.Strings.Protocol
