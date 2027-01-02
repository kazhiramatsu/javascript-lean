import Test262DynamicIndirect
import FlowDynamicActiveRequest
import FlowLinearIsolate

/-!
An exported promise occupies a single overlay cell. Install it only
over the uninitialized mutable binding and only if the overlay is empty.
The VM uses the capability id allocated by the nested import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndirectCell
open Test262 Test262.DynamicIndirect
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch isolate)
variable {s t : Extended} {x : Export} {path root : Text} {env : ModuleLive.Env}

def install (owner : String) (id : Nat) : Code Extended Unit :=
  .read fun store =>
    match store.cell (key owner),store.overlay with
    | some (.regular (.direct true none)),none =>
      .write {store with overlay := some (key owner,id)} (.done ())
    | _,_ => .blocked "default binding cannot be initialized"

theorem initialize_eq (owner : String) (id : Nat) :
    effect (install owner id) s = (bindDefault owner s id).map (Prod.mk ()) := by
  rw [install,effect,bindDefault]
  cases s.cell (key owner) with
  | none => rfl
  | some binding =>
    cases binding with
    | promise => rfl
    | regular slot =>
      cases slot with
      | direct mutable value =>
        cases mutable <;> cases value <;> cases s.overlay <;> rfl
      | _ => rfl

def nested (owner : String) (path : Text) : Code Extended Unit :=
  .read fun s =>
    (isolate ((),s.calls) (DynamicActiveComposition.capability (.literal path)
      DynamicReuse.ordinary.options)).bind fun (id,_,calls) =>
        .write {s with calls := calls} (install owner id)

theorem nested_eq (owner : String) :
    effect (nested owner path) s = (perform owner s path).map (Prod.mk ()) := by
  rw [nested,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,
    DynamicActiveComposition.capability_eq,perform,DynamicActive.dispatched]
  dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
  rw [effect,initialize_eq]

theorem nested_iff {owner : String} :
    Runs machine (nested owner path) s () t ↔ perform owner s path = some t := by
  rw [Flow.Linear.runs_iff,nested_eq]
  cases perform owner s path with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem initialized :
    Runs machine (nested x.name x.nested) (DynamicIndirect.start root env) () t ↔
      Before root x env ∧ t = finish root x env := by
  rw [nested_iff]
  constructor
  · exact reached
  · rintro ⟨ready,rfl⟩
    rw [perform,DynamicActive.dispatched]
    let z := DynamicReuse.last ⟨root,x.nested⟩ {}
    change bindDefault x.name ⟨env,none,z⟩ 1 = _
    have cell : Extended.cell ⟨env,none,z⟩ (key x.name) =
        some (.regular (.direct true none)) := ready
    rw [bindDefault,cell]
    rfl

def readDefault (x : Export) : Code Extended Binding :=
  .read fun s => fetch (ModuleLive.lookup x.db x.name "default") fun
  | .found addr => fetch (s.cell addr) fun b => .done b
  | _ => .blocked "missing default export"

theorem read_iff {b : Binding} :
    Runs machine (readDefault x) s b t ↔ s.read x = some b ∧ s = t := by
  rw [Flow.Linear.runs_iff,readDefault,effect,Extended.read]
  cases ModuleLive.lookup x.db x.name "default" with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some result =>
    cases result with
    | found addr =>
      change effect (fetch (s.cell addr) _) s = _ ↔ s.cell addr = some b ∧ s = t
      cases s.cell addr with
      | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
      | some => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
          fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩
    | _ => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩

end JsProof.JSCert.Registered.IndirectCell
