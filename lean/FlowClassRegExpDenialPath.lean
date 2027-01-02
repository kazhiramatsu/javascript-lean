import FlowClassRegExpAliasFile
import Test262RegExpCompileGuard

/-! The extracted method and optional symbol are resolved before invocation.
    The symbol allocator starts in an empty registry, separate from well-known keys. -/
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

def route (qs : List Lookup) : Plan Unit := storage.embed (path qs)

theorem route_iff {qs} :
    Runs machine (route qs) m () t ↔ Resolved m.heap qs ∧ t = m := by
  rw [route,storage.frame]
  constructor
  · rintro ⟨_,got,rfl⟩
    obtain ⟨seen,rfl⟩ := (path_effect ..).run.mp got
    exact ⟨resolves.mp seen,rfl⟩
  rintro ⟨seen,rfl⟩
  exact ⟨_,(path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩,rfl⟩

def token : Plan SymbolId := .done (Symbols.reserve (.localId 0 (some [])) []).1

theorem token_fresh :
    Runs machine token m localId m ∧ ∀ c : Symbols.Constant, c.id ≠ localId :=
  ⟨.done,fresh_symbol.2⟩

def symbolPlan : Option String → Plan Unit
  | none => .done ()
  | some k => (RegExpRecompile.ChangeFlow.read symbolLookup).bind fun _ =>
      token.bind fun id => storage.embed
        (Flow.ScriptCell.install fire globalId (key k) (.symbol id))

theorem symbol_iff {opt} : Runs machine (symbolPlan opt) m () t ↔ Symbolic m opt t := by
  cases opt with
  | none => exact ⟨fun r => by cases r;exact .none,fun r => by cases r;exact .done⟩
  | some k =>
    rw [symbolPlan,Runs.bind_iff]
    constructor
    · rintro ⟨_,u,first,rest⟩
      obtain ⟨seen,eq⟩ := read_iff.mp first
      subst u
      obtain ⟨_,_,tok,body⟩ := Runs.bind_iff.mp rest
      cases tok
      obtain ⟨_,write,rfl⟩ := storage.frame.mp body
      exact .declared seen (fun s => (Flow.ScriptCell.placed fires s).mp write)
    intro ok
    cases ok with
    | declared seen made =>
      exact ⟨_,_,read_iff.mpr ⟨seen,rfl⟩,.bind token_fresh.1 (storage.frame.mpr
        ⟨_,(Flow.ScriptCell.placed fires true).mpr (made true),rfl⟩)⟩

theorem symbol_checked {opt} : Runs machine (symbolPlan opt) m () t ↔ symbol m opt = some t := by
  rw [symbol_iff]
  refine ⟨?_,symbolic⟩
  intro ready
  cases ready with
  | none => rfl
  | declared seen made =>
    rw [symbol,ite_eq_left (checked.mpr seen),
      (Flow.ScriptCell.installed fires).mp ((Flow.ScriptCell.placed fires true).mpr (made true))]
    rfl

end JsProof.Test262.RegExpCompileGuard.GuardFlow
