import FlowClassRegExpBirthRead

/-! Both names are reserved before either initializer. The second
    allocation receives the first allocation's heap and flags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBirth.BirthFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringFlags (Realm Scope)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext (Literal)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpKind (initial)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def comparePlan (a b : Binding) (same : Bool) : Plan Unit :=
  (reserve a.name).bind fun _ => (reserve b.name).bind fun _ =>
    (make a).bind fun v => (make b).bind fun w =>
      (heapCell.embed (path [lookup a.name v.2,lookup b.name w.2])).bind fun _ =>
        expectTrue (decide (decide (v.2 = w.2) = same))

theorem comparison {r a b same t} (ran : Runs machine (comparePlan a b same) r () t) :
    Compared r a b same t := by
  obtain ⟨_,x,d1,next⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,y,d2,next⟩ := Runs.bind_iff.mp next
  obtain ⟨⟨p,i⟩,u,v,next⟩ := Runs.bind_iff.mp next
  obtain ⟨⟨q,j⟩,f,w,next⟩ := Runs.bind_iff.mp next
  obtain ⟨_,_,reads,done⟩ := Runs.bind_iff.mp next
  obtain ⟨_,lookup,rfl⟩ := heapCell.frame.mp reads
  obtain ⟨read,rfl⟩ := (path_effect ..).run.mp lookup
  rw [heapCell.untouched] at done
  obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp done
  have left := created (make_iff.mp v)
  have right := created (make_iff.mp w)
  exact ⟨x,y,_,_,reserved.mp d1,reserved.mp d2,left,right,rfl,resolves.mp read,
    left.preserves right,right.target,left.separate right,
    (of_decide_eq_true ok).symm.trans (decide_eq_false (left.separate right))⟩

theorem compare_iff {r a b same} : (∃ t, Runs machine (comparePlan a b same) r () t) ↔
    ∃ t, Compared r a b same t := by
  constructor
  · exact fun ⟨t,ran⟩ => ⟨t,comparison ran⟩
  rintro ⟨_,x,y,v,w,d1,d2,first,second,rfl,read,_,_,ne,rfl⟩
  have one : Runs machine (make a) y (v.parsed,v.id) (replay y.scope a v) :=
    rebuild first y.scope
  have two := rebuild second (replay y.scope a v).scope
  refine ⟨_,.bind (reserved.mpr d1) (.bind (reserved.mpr d2) (.bind one
    (.bind two (.bind (a := ()) (heapCell.frame.mpr ⟨w.realm.heap,?_,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true (decide_eq_false ne),rfl⟩)))))⟩
  exact (path_effect ..).run.mpr ⟨resolves.mpr read,rfl⟩

theorem distinct {r a b t} : ¬ Runs machine (comparePlan a b true) r () t := by
  intro ran
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,no⟩ := comparison ran
  cases no

end JsProof.Test262.RegExpBirth.BirthFlow
