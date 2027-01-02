import FlowClassRecompileTableCall
import FlowClassRegExpCellFile
import FlowLinearIsolate
import Test262RegExpRecompile

/-! The literal profile has no implicit user-defined conversion port.
    Dynamic property dispatch is still available when lastIndex is set. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)

abbrev Plan := Flow.Linear.Code Machine

def port : Flow.Recompile.Port RegExpCell.Rule State :=
  ⟨fire,fun _ => .blocked "unsupported pattern conversion"⟩

theorem models : Flow.Recompile.Models port runtime :=
  ⟨fires,fun _ => Flow.Effect.Implements.blocked _⟩

theorem respects : Flow.Recompile.Respects runtime := by
  intro m n x a t _ ran
  cases ran

theorem supports : RegExpSetSite.SiteFlow.Models RegExpCell.CellFlow.engine language :=
  RegExpCell.CellFlow.supports

variable {m n : Machine}

def constructor (ctor : Bool) : Plan Unit :=
  if ctor then storage.embed (RegExpMatch.AccessFlow.check RegExpModifier.ctorName) else .done ()

theorem constructor_iff {ctor} : Runs machine (constructor ctor) m () n ↔
    (ctor = true → RegExpModifier.ctorName.Read m.heap) ∧ n = m := by
  cases ctor
  · exact ⟨fun ran => by cases ran; exact ⟨fun no => (nomatch no),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq;exact .done⟩
  constructor
  · intro ran
    obtain ⟨_,step,rfl⟩ := storage.frame.mp ran
    obtain ⟨seen,rfl⟩ := (check_effect ..).run.mp step
    exact ⟨fun _ => checked.mp seen,rfl⟩
  rintro ⟨seen,rfl⟩
  exact storage.frame.mpr ⟨_,(check_effect ..).run.mpr ⟨checked.mpr (seen rfl),rfl⟩,rfl⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
