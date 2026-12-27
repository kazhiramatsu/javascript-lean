import Test262IntrinsicVerify

/-!
Only function references have a selected name or length. A symbolic
method needs two distinct global bindings in a fresh ordinary realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Site.Cohesive (s : Site) : Prop :=
  match s.slot with
  | .direct => True
  | _ => s.tag = .function

def Target.Separated : Target → Prop
  | .symbolic root _ => key "Symbol" ≠ key root
  | .path _ => True

theorem separated {src : Target} {info} (ok : src.info = some info) :
    src.Separated := by
  cases src with
  | path _ => trivial
  | symbolic x k =>
    unfold Target.info at ok
    rw [Target.Separated]
    obtain ⟨_,guarded,_⟩ := unpack ok
    exact of_decide_eq_true (GeneratorMeta.guarded guarded)

theorem cohesive {p : Program} {s : Site} (ok : Approved p s) :
    p.target.Separated ∧ s.Cohesive := by
  have lookup := ok.found
  rw [Program.site,siteAt] at lookup
  obtain ⟨⟨tag,mutable⟩,info,next⟩ := unpack lookup
  refine ⟨separated info,?_⟩
  cases sel : p.selection with
  | direct =>
    rw [sel] at next
    cases next
    trivial
  | name =>
    rw [sel] at next
    cases tag with
    | function => obtain ⟨m,_,result⟩ := unpack next; cases result; rfl
    | _ => cases next
  | length =>
    rw [sel] at next
    cases tag with
    | function => obtain ⟨m,_,result⟩ := unpack next; cases result; rfl
    | _ => cases next
end JsProof.Test262.IntrinsicVerify
