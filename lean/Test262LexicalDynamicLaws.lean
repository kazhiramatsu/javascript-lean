import Test262LexicalDynamicRun

/-!
All programs in the grammar have at least one admissible mode. These postconditions range over both ambient modes and arbitrary payloads before restricting the reader to the Test262 profiles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Objects
open GeneratorMeta (key num unpack repack)

theorem indirect_post (caller : Bool) (a : Statement) :
    run caller (.indirect a) = some (required (.indirect a)) := by
  cases a with
  | bare x => cases x <;> rfl
  | assign x n => cases x <;> rfl

theorem alias_preserved (caller : Bool) (a : Statement) :
    ∃ out, run caller (.indirect a) = some out ∧
      out.state.global.own (key "s") = some (.data intrinsic true true false) ∧
      out.value = imported a := by
  refine ⟨_,indirect_post ..,?_,rfl⟩
  cases a with
  | bare x => cases x <;> rfl
  | assign x n => cases x <;> rfl

theorem created_post (caller : Bool) (x : Restricted) :
    run caller (.createdOnly x) = some (required (.createdOnly x)) := by
  cases x <;> rfl

theorem called_post (caller : Bool) (x : Restricted) (n) :
    run caller (.called x n) = some (required (.called x n)) := by
  cases x <;> rfl

theorem catches (caller : Bool) (x : Restricted) :
    run caller (.caught x) = some (required (.caught x)) := by
  cases x <;> rfl

theorem complete (p : Program) : Observed p := by
  intro caller valid
  cases p with
  | indirect a => exact indirect_post ..
  | createdOnly x => exact created_post ..
  | called x n => exact called_post ..
  | caught x => exact catches ..
  | direct | ordinary => cases caller <;> first | rfl | cases valid
  | hoisted x => cases caller <;> cases x <;> first | rfl | cases valid

theorem executed (p : Program) :
    ∃ c, allowed (family p) c = true ∧ run c p = some (required p) := by
  have h : ∃ c, allowed (family p) c = true := by
    cases family p with
    | both | direct | names => exact ⟨false,rfl⟩
    | strict => exact ⟨true,rfl⟩
  obtain ⟨c,m⟩ := h
  exact ⟨c,m,complete p c m⟩

end JsProof.Test262.LexicalDynamic
