import FlowModuleDeferredActions

/-!
String keys other than "then" request the namespace's exports. The
binding is read from the resulting state. Symbol keys can be inspected
even when an earlier body invocation threw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleNamespace (Key Descriptor)
open ModuleLive (V)

variable {S : Type} {sys : System S} {m : Linked S}

def exports (m : Linked S) : Code S (List String) :=
  onSuccess force fun _ => .done (.ok m.names)

def has (m : Linked S) (k : Key) : Code S Bool :=
  match ModuleDeferred.mapped k with
  | none => .done (.ok (ModuleDeferred.ordinary k).isSome)
  | some x => onSuccess (exports m) fun names => .done (.ok (names.any fun y => decide (x = y)))

def own (m : Linked S) (k : Key) : Code S (Option Descriptor) :=
  match ModuleDeferred.mapped k with
  | none => .done (.ok (ModuleDeferred.ordinary k))
  | some x =>
    onSuccess (exports m) fun names =>
      if names.any (fun y => decide (x = y)) then
        .read fun c =>
          match m.binding c.state x with
          | .ok v => .done (.ok (some (ModuleNamespace.exported v)))
          | .error e => .done (.error e)
      else .done (.ok none)

def get (m : Linked S) (k : Key) : Code S V :=
  onSuccess (own m k) fun d => .done (.ok ((d.map (·.value)).getD ModuleLive.undef))

def keys (m : Linked S) : Code S (List Key) :=
  onSuccess (exports m) fun names => .done (.ok (names.map Key.name ++ [.tag]))

theorem exports_iff (impl : Handles sys m.body) : Models sys (exports m) (ModuleDeferred.exports m) :=
  Models.continue (activated impl) fun _ => Models.pure m.names

theorem has_iff (impl : Handles sys m.body) (k) : Models sys (has m k) (ModuleDeferred.has m k) := by
  rw [has,ModuleDeferred.has]
  cases ModuleDeferred.mapped k with
  | none => exact Models.pure _
  | some x => exact Models.continue (exports_iff impl) fun _ => Models.pure _

theorem own_iff (impl : Handles sys m.body) (k) :
    Models sys (own m k) (ModuleDeferred.own m k) := by
  rw [own,ModuleDeferred.own]
  cases ModuleDeferred.mapped k with
  | none => exact Models.pure _
  | some x =>
    apply Models.continue (exports_iff impl)
    intro names
    cases names.any (fun y => decide (x = y)) with
    | false => exact Models.pure none
    | true =>
      intro s v t
      rw [ite_eq_left rfl,ite_eq_left rfl,Flow.Runs.read_iff]
      cases m.binding s.state x <;> rw [Flow.Runs.done_iff,Prod.mk.injEq]

theorem get_iff (impl : Handles sys m.body) (k) : Models sys (get m k) (ModuleDeferred.get m k) :=
  Models.continue (own_iff impl k) fun _ => Models.pure _

theorem keys_iff (impl : Handles sys m.body) : Models sys (keys m) (ModuleDeferred.keys m) :=
  Models.continue (exports_iff impl) fun _ => Models.pure _

theorem ordinary (m : Linked S) (s : Cell S) :
    Runs sys (get m (.name "then")) s (.ok ModuleLive.undef) s ∧
      Runs sys (get m .tag) s (.ok (ModuleLive.string "Deferred Module")) s := ⟨.done,.done⟩

theorem saved_throw {e : Runtime.Error} {k : Key} (key : ModuleDeferred.mapped k ≠ none)
    (s : S) : Runs sys (get m k) ⟨s,some (.error e)⟩ (.error e) ⟨s,some (.error e)⟩ := by
  rw [get,own]
  cases h : ModuleDeferred.mapped k with
  | none => exact False.elim (key h)
  | some => exact .read .done

end JsProof.Test262.ModuleDeferredComposition
