import FlowClassRegExpSiteExecute
import FlowClassRegExpContextRun
import FlowLinearIsolate
import Test262RegExpMatchReject

/-! Allocate a literal only when necessary. Species checks reuse
    one newly allocated holder throughout all iterations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchReject.RejectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open RegExpMatch (literalId initial operations Construct)
open RegExpMatch.AccessFlow (path path_effect resolves assign_effect)
open SpeciesConstructor (ctorKey)
open StringScripts (World proto)
open StringScripts.StringFlow (V Code fire fires basic basic_effect allocate)
open StringMatchIterator (species)
variable {g : Gate} {p : Program} {x : Probe} {h t u : World} {v : V}

def fresh : Code Unit :=
  .read fun h =>
    (Flow.Linear.isolate {initial with heap := h} (RegExpContext.ContextFlow.allocate [])).bind fun pair =>
      .write pair.2.heap (.done ())

theorem fresh_iff :
    Runs machine fresh initial.heap () t ↔ t = receiver.heap := by
  rw [Flow.Linear.runs_iff,fresh,effect,sequence,Flow.Linear.isolate_eq,
    RegExpContext.ContextFlow.allocate_effect]
  change some ((),receiver.heap) = some ((),t) ↔ _
  exact ⟨fun ok => by cases ok; rfl,fun eq => by rw [eq]⟩

def install : Gate → Code Unit
  | .borrowed => .done ()
  | .constructor => fresh
  | .species => fresh.bind fun _ =>
    (allocate (proto 0)).bind fun i => RegExpMatch.AccessFlow.assign literalId ctorKey (.object i)

theorem install_iff : Runs machine (install g) initial.heap () h ↔ begin g = some h := by
  cases g with
  | borrowed =>
    constructor <;> intro ok <;> cases ok <;> first | exact .done | rfl
  | constructor =>
    rw [install,fresh_iff]
    exact ⟨fun eq => by cases eq; rfl,fun ok => by cases ok; rfl⟩
  | species =>
    rw [install,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,new,more⟩
      cases fresh_iff.mp new
      obtain ⟨_,_,alloc,write⟩ := Runs.bind_iff.mp more
      have eq := Flow.Linear.runs_iff.mp alloc
      change some (receiver.heap.allocate (proto 0)) = _ at eq
      cases eq
      exact (Flow.Linear.Commands.exact_run (assign_effect ..)).mp write
    intro ok
    exact ⟨(),_,fresh_iff.mpr rfl,.bind (a := holder) (u := (receiver.heap.allocate (proto 0)).2)
      (Flow.Linear.runs_iff.mpr rfl) ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr ok)⟩

theorem began_iff : Runs machine (install g) initial.heap () h ↔ Began g h := by
  rw [install_iff]
  refine ⟨began,?_⟩
  intro ok
  cases ok with
  | borrowed | constructor => rfl
  | species _ _ set => exact RegExpMatch.AccessFlow.assigned.mpr set

end JsProof.Test262.RegExpMatchReject.RejectFlow
