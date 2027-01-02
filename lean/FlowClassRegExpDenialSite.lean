import FlowClassRegExpDenialPath

/-! Enter either a bound matcher or an extracted prototype method. Method
    extraction retains the declaration and the value bound before Symbol(). -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileGuard.GuardFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpRecompile (Machine methodId initial runtime Expect)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session
  read_iff beginScript begin_iff start_again models port respects)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
variable {m n t : Machine}

def setup : Site → Plan ObjectId
  | .bound k x => beginScript k x
  | .borrowed k opt => (reserves (names k opt)).bind fun _ =>
      (route intrinsic).bind fun _ => (place k .undef methodId).bind fun _ =>
        (symbolPlan opt).bind fun _ => .done methodId

theorem setup_iff {site i} :
    Runs machine (setup site) initial i t ↔ prepare site = some (i,t) := by
  cases site with
  | bound => exact begin_iff
  | borrowed k opt =>
    rw [setup,Runs.bind_iff,prepare,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,_,decl,rest⟩
      obtain ⟨_,u,look,next⟩ := Runs.bind_iff.mp rest
      obtain ⟨seen,eq⟩ := route_iff.mp look
      subst u
      obtain ⟨_,_,write,more⟩ := Runs.bind_iff.mp next
      obtain ⟨_,_,make,done⟩ := Runs.bind_iff.mp more
      cases done
      refine ⟨_,reserves_iff.mp decl,?_⟩
      rw [ite_eq_left (resolves.mpr seen),place_iff.mp write]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [symbol_checked.mp make]
      rfl
    rintro ⟨m,decl,rest⟩
    split at rest
    next paths =>
      obtain ⟨t,set,more⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,make,done⟩ := Assign.bind_some_iff.mp more
      cases done
      exact ⟨_,_,reserves_iff.mpr decl,.bind (route_iff.mpr ⟨resolves.mp paths,rfl⟩)
        (.bind (place_iff.mpr set) (.bind (symbol_checked.mpr make) .done))⟩
    next => cases rest

theorem setup_again {site i} (ready : Prepared site i m) :
    ∃ t, Runs machine (setup site) initial i t ∧ Same m t := by
  cases ready with
  | bound first =>
    obtain ⟨u,entry,last⟩ := start_again first
    exact ⟨u,begin_iff.mpr entry,last⟩
  | borrowed decl look write make =>
    exact ⟨_,.bind (declared_iff.mpr decl) (.bind (route_iff.mpr ⟨look,rfl⟩)
      (.bind (placed_iff.mpr write) (.bind (symbol_iff.mpr make) .done))),Same.refl _⟩

end JsProof.Test262.RegExpCompileGuard.GuardFlow
