import Test262StringMutationRun

/-! Effects of the supported references. The only external getter in
this fragment throws. Every successful reference leaves the original
heap intact. In particular, a parent test can resolve the ancestor
first, as required by call evaluation order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringMutation
open Objects
open StringScripts (World getter)

theorem successful {h t : World} (step : Read getter h v d (.normal x,t)) :
    t = h := by cases step <;> rfl

theorem get_state (step : Get getter h i k r n (.normal v,t)) : t = h := by
  obtain ⟨_,_,ok⟩ := step
  exact successful ok

theorem unchanged (step : reference h base = some (v,t)) : t = h := by
  cases base with
  | string => exact get_state (read_iff.mp step)
  | prototype =>
    obtain ⟨_,_,first,second⟩ := prototype_reads step
    exact (get_state second).trans (get_state first)
  | objectPrototype => cases step;rfl
  | localName =>
    obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp step
    cases last
    rfl

theorem parent_first (step : Step h (.test base (.parent ancestor)) t) :
    ∃ i j, reference h ancestor = some (.object j,h) ∧
      reference h base = some (.object i,h) ∧
      Lineage.isPrototypeOf StringCreation.boxes h (.object j) (.object i) =
        some (.normal true,t) ∧ Reach h i j ∧ t = h := by
  cases step with
  | @test _ v _ _ _ target rest =>
    cases v with
    | symbol | primitive => cases rest
    | object i =>
      obtain ⟨j,first,path,call⟩ := chain rest
      have eq := unchanged target
      cases eq
      cases unchanged first
      exact ⟨i,j,first,target,call,path,rfl⟩

theorem before_after :
    toStringAt StringCreation.initial 13 =
      some (.normal (.primitive (.text [])),StringCreation.initial) ∧
    ∃ t, Removed StringCreation.initial t ∧
      Get getter t 13 Conversion.toStringKey (.object 13) 3 (.normal (.object 3),t) ∧
      Tagging.Describes tags t (.object 13)
        (.normal (Tagging.surround (Tagging.ascii "String")),t) := by
  let t := StringCreation.initial.setNode 13 (StringCreation.prototype.erase Conversion.toStringKey)
  have method : Get getter t 13 Conversion.toStringKey (.object 13) 3
      (.normal (.object 3),t) := get_iff.mpr rfl
  exact ⟨rfl,t,remove_iff.mp rfl,method,borrowed method rfl⟩

end JsProof.Test262.StringMutation
