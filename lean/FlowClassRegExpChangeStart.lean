import FlowClassRegExpChangeAllocation

/-! Reserve the var, create the first literal, then initialize the binding
    using the same object identity. Neither global write affects the slots. -/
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
variable {m n t : Machine}

def declare (name : String) : Plan Unit :=
  storage.embed (Flow.ScriptCell.reserve globalId (key name))

def place (name : String) (i : ObjectId) : Plan Unit :=
  storage.embed (Flow.ScriptCell.install fire globalId (key name) (.object i))

def beginScript (name : String) (x : Literal) : Plan ObjectId :=
  (declare name).bind fun _ =>
    (build false x).bind fun i =>
      (place name i).bind fun _ => .done i

theorem begin_iff {name x i} : Runs machine (beginScript name x) initial i t ↔
    start name x = some (i,t) := by
  rw [beginScript,Runs.bind_iff,start]
  constructor
  · rintro ⟨_,_,decl,more⟩
    obtain ⟨h,first,rfl⟩ := storage.frame.mp decl
    obtain ⟨_,_,made,last⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp last
    obtain ⟨_,put,rfl⟩ := storage.frame.mp set
    cases done
    have init : RegExpBirth.declare (realm initial) name = some {realm initial with heap := h} := by
      rw [RegExpBirth.declare]
      erw [Flow.ScriptCell.reserve_iff.mp first]
      rfl
    rw [init]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    erw [build_iff.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    erw [(Flow.ScriptCell.installed fires).mp put]
    rfl
  intro script
  obtain ⟨a,declared,more⟩ := Assign.bind_some_iff.mp script
  obtain ⟨⟨j,w⟩,made,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨h,put,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  have decl := (RegExpBirth.declared declared).2 true
  exact ⟨_,_,storage.frame.mpr ⟨a.heap,(Flow.ScriptCell.introduced _).mpr decl,rfl⟩,
    .bind (build_iff.mpr made) (.bind (storage.frame.mpr
      ⟨h,(Flow.ScriptCell.installed fires).mpr put,rfl⟩) .done)⟩

theorem start_again {name x i} (entry : Started name x i m) :
    ∃ u, start name x = some (i,u) ∧ Same m u := by
  obtain ⟨a,t,decl,created,slots,placed⟩ := entry
  have reserved := RegExpCell.CellFlow.reserve_iff.mp (RegExpBirth.BirthFlow.reserved.mpr decl)
  obtain ⟨w,ran,last⟩ := allocate_again (Same.refl _) created
  have put := (Flow.ScriptCell.installed fires).mp
    ((Flow.ScriptCell.placed fires true).mpr (placed true))
  rw [last.heap] at put
  refine ⟨{w with heap := m.heap},?_,rfl,?_⟩
  · rw [start,reserved]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ran]
    dsimp only [Option.bind_some]
    rw [put]
    rfl
  intro j;rw [slots];exact last.slot j

end JsProof.Test262.RegExpRecompile.ChangeFlow
