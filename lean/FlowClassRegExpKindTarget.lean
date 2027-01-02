import FlowClassRegExpModifierCreate
import FlowClassRegExpModifierScope
import Test262RegExpKind

/-! Creation installs both the object and the original flags.
    The capability record is fresh: neither a Call nor a Construct
    operation can reach user code on the new regular expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpKind.KindFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringFlags (Realm)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpModifier (Source Entered entered)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (check check_effect checked path path_effect resolves)
open PrimitiveDispatch (Mode capable fresh)
open RegExpInvalid (harnessName)

def observe (x : RegExpMatch.Lookup) : Plan Unit := heapCell.embed (RegExpMatch.AccessFlow.check x)

theorem observe_iff {r u : Realm} {x} :
    Runs machine (observe x) r () u ↔ x.Read r.heap ∧ u = r := by
  rw [observe,heapCell.frame]
  constructor
  · rintro ⟨_,read,hu⟩
    subst u
    obtain ⟨yes,rfl⟩ := (check_effect x r.heap).run.mp read
    exact ⟨checked.mp yes,heapCell.untouched r⟩
  rintro ⟨yes,h⟩
  subst u
  exact ⟨r.heap,(check_effect ..).run.mpr ⟨checked.mpr yes,rfl⟩,heapCell.untouched r⟩

def build (s : Source) : Plan Frame :=
  (createPlan s).bind fun pair => .read fun t => .done (receiver t.heap pair.2)

theorem build_iff {s r u} : Runs machine (build s) initial r u ↔
    ∃ p i, RegExpModifier.createRx initial s = some (p,i,u) ∧ r = receiver u.heap i := by
  rw [build,Runs.bind_iff]
  constructor
  · rintro ⟨⟨p,i⟩,t,made,next⟩
    cases Runs.read_iff.mp next
    exact ⟨_,_,create_iff.mp made,rfl⟩
  rintro ⟨_,_,made,rfl⟩
  exact ⟨_,_,create_iff.mpr made,Runs.read_iff.mpr .done⟩

theorem builds {s p i t} (entry : Entered initial s p i t) :
    Runs machine (build s) initial (receiver t.heap i)
      ⟨t.heap,scopeAfter initial.scope i s.x.code⟩ :=
  build_iff.mpr ⟨p,i,reconstruct entry initial.scope,rfl⟩

def failCall (r : Frame) (mode : Mode) : Plan Frame :=
  if capable r.caps mode (.object r.id) then .blocked "callable target"
  else (heapCell.embed (allocate (RegExpFault.fault typePrototype))).bind fun id =>
    .read fun t => .done ⟨t.heap,fresh r.caps id,id⟩

theorem fails (u : Realm) (i mode) :
    effect (failCall (receiver u.heap i) mode) u =
      some (caught (receiver u.heap i),⟨(caught (receiver u.heap i)).heap,u.scope⟩) := by
  rw [failCall,((plain u.heap i).1 mode).1,ite_eq_right (by decide),sequence,heapCell.embedded]
  rfl

end JsProof.Test262.RegExpKind.KindFlow
