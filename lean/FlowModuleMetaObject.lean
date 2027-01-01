import FlowModuleLocals
import Test262ModuleMetaEval

/-!
Use the record owner as the import.meta cache key. Get the object before
querying or editing its own fields. A function imported under a different
name reads the metadata of its declaring module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleMetaComposition
open ModuleMeta (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleMeta (ensure)
abbrev Code := Flow.Linear.Code World

def acquire (owner : String) : Code Nat :=
  .read fun s =>
    let (i,h) := ensure s.objects owner
    .write {s with objects := h} (.done i)

def current (owner : String) : Code Objects.Value :=
  (acquire owner).bind fun i => .done (.object i)

def inspect (owner : String) (f : Objects.Object → Option Objects.Value) : Code Objects.Value :=
  (acquire owner).bind fun i =>
    (query fun s => s.objects.heap.node i).bind fun obj => fetch (f obj) fun v => .done v

def edit (owner : String) (f : Objects.Object → Option Objects.Object) : Code Unit :=
  (acquire owner).bind fun i =>
    (query fun s => s.objects.heap.node i).bind fun obj => fetch (f obj) fun next =>
      record fun s => {s with objects := {s.objects with heap := s.objects.heap.setNode i next}}

def call (caller x : String) : Code Objects.Value :=
  (query fun s => ModuleMeta.address s caller x).bind fun site =>
    (query fun s => ModuleMeta.lookup site s.functions).bind fun returns =>
      (current site.owner).bind fun v => .done (if returns then v else .undef)

theorem acquired (owner : String) (s : World) :
    effect (acquire owner) s =
      some ((ensure s.objects owner).1,{s with objects := (ensure s.objects owner).2}) := rfl

theorem current_eq (owner : String) (s : World) :
    effect (current owner) s = some (ModuleMeta.current s owner) := rfl

theorem inspect_eq (owner : String) (f : Objects.Object → Option Objects.Value) (s : World) :
    effect (inspect owner f) s = ModuleMeta.inspectCurrent s owner f := by
  rw [inspect,Flow.Linear.sequence,acquired,ModuleMeta.inspectCurrent]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [after_query]
  cases (ensure s.objects owner).2.heap.node (ensure s.objects owner).1 with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases f o <;> rfl

theorem edit_eq (owner : String) (f : Objects.Object → Option Objects.Object) (s : World) :
    effect (edit owner f) s = (ModuleMeta.edit s owner f).map (Prod.mk ()) := by
  rw [edit,Flow.Linear.sequence,acquired,ModuleMeta.edit]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [after_query]
  cases (ensure s.objects owner).2.heap.node (ensure s.objects owner).1 with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases f o <;> rfl

theorem call_eq (caller x : String) (s : World) :
    effect (call caller x) s = ModuleMeta.call s caller x := by
  rw [call,after_query,ModuleMeta.call]
  cases ModuleMeta.address s caller x with
  | none => rfl
  | some site =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query]
    cases ModuleMeta.lookup site s.functions <;> rfl

theorem imported {s : World} {caller name : String} {site : ModuleLive.Location}
    (link : ModuleLive.slot ⟨caller,name⟩ s.locals = some (.indirect site))
    (returns : ModuleMeta.lookup site s.functions = some true) :
    Runs machine (call caller name) s (ModuleMeta.current s site.owner).1
      (ModuleMeta.current s site.owner).2 := by
  rw [Flow.Linear.runs_iff,call_eq,ModuleMeta.imported_context link returns]

theorem retained {s t : World} {owner : String} {f : Objects.Object → Option Objects.Object}
    (run : Runs machine (edit owner f) s () t) :
    ModuleMeta.cached owner t.objects.metadata = some (ensure s.objects owner).1 :=
  ModuleMeta.edit_retains_identity ((ModuleLocals.exact_step (edit_eq owner f s)).mp run)

end JsProof.Test262.ModuleMetaComposition
