import FlowClassRegExpCloneScope

/-! Resolve the alias by the call shortcut, then write a fresh key
    through the first name and read it through the second. The final
    heap retains the new ordinary own property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIdentity.IdentityFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpModifier (Source ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm Scope)
open RegExpCopy (Pair Cloned cloned)
open RegExpCopy.CopyFlow (Represents choose choose_iff identity_native identity_ctor clone clone_iff)
open RegExpCoercion.CoerceFlow (undefinedPlan undefined_iff)
open RegExpUndefined (Form initial)
open PrimitiveHome (key)

theorem argument (f : Form) : Represents (undefinedPlan f)
    (fun h => RegExpUndefined.Evaluated h f .undef) := undefined_iff

def experiment (p : Probe) (first second : ObjectId) : Code Unit :=
  (Flow.OrdinaryAccess.lookup first (key p.name) 3).bind fun
    | some _ => .blocked "test requires an absent key"
    | none => (assign first (key p.name) (num p.write)).bind fun _ =>
        RegExpMatch.AccessFlow.check (p.lookup second)

theorem experiment_iff {p i j h t} :
    Runs machine (experiment p i j) h () t ↔
      Search h i (key p.name) 3 none ∧
      Objects.Set StringScripts.getter h i (key p.name) (num p.write) (.object i) 3
        (.normal true,t) ∧ (p.lookup j).Read t := by
  rw [experiment,Runs.bind_iff]
  constructor
  · rintro ⟨(_|_),u,miss,rest⟩
    · obtain ⟨absent,eq⟩ := Flow.OrdinaryAccess.unchanged.mp miss
      rw [← eq] at rest
      obtain ⟨_,w,wrote,read⟩ := Runs.bind_iff.mp rest
      obtain ⟨found,same⟩ := (check_effect ..).run.mp read
      have write := (Flow.Linear.Commands.exact_run (assign_effect ..)).mp wrote
      rw [same]
      exact ⟨search_iff.mpr absent,assigned.mp write,checked.mp found⟩
    cases rest
  rintro ⟨absent,wrote,read⟩
  exact ⟨_,_,Flow.OrdinaryAccess.unchanged.mpr ⟨search_iff.mp absent,rfl⟩,
    .bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr wrote))
      ((check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩)⟩

def alias (s : Source) (f : Form) (p : Probe) : Plan Unit :=
  (createPlan s).bind fun b =>
    (choose (undefinedPlan f) .call b.2 s.x.pattern .undef).bind fun
      | .normal (.reuse j) => heapCell.embed (experiment p b.2 j)
      | _ => .blocked "expected constructor call identity"

theorem alias_iff {s f p} :
    (∃ t, Runs machine (alias s f p) (initial f) () t) ↔ Aliased s f p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨⟨term,i⟩,r,first,tail⟩ := Runs.bind_iff.mp ran
    have made := entered (create_iff.mp first)
    have shortcut := (identity_ctor f).reuse (identity_native f) made
    obtain ⟨out,u,choice,more⟩ := Runs.bind_iff.mp tail
    obtain ⟨name,evaluated,eq,keep⟩ := (choose_iff (argument f) shortcut).mp choice
    rw [eq,keep] at more
    obtain ⟨h,seen,_⟩ := heapCell.frame.mp more
    obtain ⟨miss,wrote,read⟩ := experiment_iff.mp seen
    exact ⟨term,i,r,made,name,evaluated,shortcut,miss,h,wrote,read⟩
  rintro ⟨term,i,r,made,name,evaluated,_,miss,h,wrote,read⟩
  have first := reconstruct made (initial f).scope
  have shortcut := (identity_ctor f).reuse (identity_native f) (entered first)
  refine ⟨⟨h,scopeAfter (initial f).scope i s.x.code⟩,.bind (create_iff.mpr first)
    (.bind ((choose_iff (argument f) shortcut).mpr ⟨name,evaluated,rfl,rfl⟩) ?_)⟩
  exact heapCell.frame.mpr ⟨h,experiment_iff.mpr ⟨miss,wrote,read⟩,rfl⟩

end JsProof.Test262.RegExpIdentity.IdentityFlow
