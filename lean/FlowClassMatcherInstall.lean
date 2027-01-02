import FlowClassMatcherBody

/-! First assign the prototype method, then create a distinct receiver.
    The literal's original flags remain in the realm's private table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMatcher.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open StringFlags (Scope Realm prototype)
open StringFlags.FlagFlow (handler handles lookup_iff probe probe_iff allocation)
open RegExpContext.ContextFlow (Plan heapCell allocate)

def initial : Realm := ⟨start,{}⟩

def change (p : Script) : Code Unit :=
  (Flow.OrdinaryAccess.set (handler {}) prototype (StringHook.property p.method)
    closure (.object prototype) 3).bind fun
  | .normal true => .done ()
  | _ => .blocked "prototype update failed"

theorem change_iff {p h} : Runs machine (change p) start () h ↔
    Objects.Set (StringFlags.getter {}) start prototype (StringHook.property p.method)
      closure (.object prototype) 3 (.normal true,h) := by
  rw [change,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,_,update,done⟩
    rcases out with (_|_)|_|_ <;> cases done
    exact Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff (handles {}) ..).mp update)
  intro yes
  exact ⟨_,_,(Flow.OrdinaryAccess.set_iff (handles {}) ..).mpr (Objects.set_iff.mp yes),.done⟩

def build (p : Script) : Plan ObjectId :=
  (heapCell.embed (change p)).bind fun _ => allocate p.rx.codes

theorem build_iff {p i r} : Runs machine (build p) initial i r ↔ Prepared p i r := by
  rw [build,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,ran,more⟩
    obtain ⟨h,write,rfl⟩ := heapCell.frame.mp ran
    exact ⟨h,change_iff.mp write,allocation.mp more⟩
  rintro ⟨h,write,alloc⟩
  exact ⟨(),⟨h,{}⟩,heapCell.frame.mpr ⟨h,change_iff.mpr write,rfl⟩,allocation.mpr alloc⟩

end JsProof.Test262.StringMatcher.MatcherFlow
