import FlowModuleDeferredExports

/-!
Direct assignment uses the namespace's rejecting Set. A super write
on an ordinary base must first query the receiver's own descriptor.
Both the lookup and a subsequent definition can demand the exports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleNamespace (Key Change compatible)
open ModuleLive (V)

variable {S : Type} {sys : System S} {m : Linked S}

def defineOwn (m : Linked S) (k : Key) (change : Change) : Code S Bool :=
  onSuccess (own m k) fun d => .done (.ok (d.any (fun desc => compatible desc change)))

def deleteKey (m : Linked S) (k : Key) : Code S Bool :=
  onSuccess (has m k) fun b => .done (.ok (!b))

def assign (_m : Linked S) (_k : Key) (_v : V) : Code S Bool := .done (.ok false)

def createData (m : Linked S) (k : Key) (v : V) : Code S Bool :=
  defineOwn m k {value := some v, configurable := some true, enumerable := some true, writable := some true}

def receiverSet (m : Linked S) (k : Key) (v : V) : Code S Bool :=
  onSuccess (own m k) fun
    | none => createData m k v
    | some desc =>
      if desc.writable then defineOwn m k {value := some v} else .done (.ok false)

theorem define_iff (impl : Handles sys m.body) (k change) :
    Models sys (defineOwn m k change) (ModuleDeferred.defineOwn m k change) :=
  Models.continue (own_iff impl k) fun _ => Models.pure _

theorem delete_iff (impl : Handles sys m.body) (k) :
    Models sys (deleteKey m k) (ModuleDeferred.deleteKey m k) :=
  Models.continue (has_iff impl k) fun _ => Models.pure _

theorem assign_iff (m : Linked S) (k v) :
    Models sys (assign m k v) (ModuleDeferred.setKey m k v) := Models.pure false

theorem create_iff (impl : Handles sys m.body) (k v) :
    Models sys (createData m k v) (ModuleDeferred.createData m k v) :=
  define_iff impl _ _

theorem receiver_iff (impl : Handles sys m.body) (k v) :
    Models sys (receiverSet m k v) (ModuleDeferred.receiverSet m k v) := by
  apply Models.continue (own_iff impl k)
  intro desc
  cases desc with
  | none => exact create_iff impl k v
  | some d =>
    dsimp only
    cases d.writable
    · exact Models.pure false
    · exact define_iff impl _ _

theorem distinct {sys : System ModuleDeferred.Log} {d : ModuleDeferred.Dependency} (impl : Handles sys d.linked.body)
    (log : ModuleDeferred.Log) (v : V) :
    let k := Key.name "notExported"
    Runs sys (assign d.linked k v) ⟨log,none⟩ (.ok false) ⟨log,none⟩ ∧
    Runs sys (receiverSet d.linked k v) ⟨log,none⟩ (.ok false)
      ⟨log ++ [d.event],some (.ok ())⟩ :=
  ⟨.done,(receiver_iff impl _ _).mpr (ModuleDeferred.receiver_queries d log v)⟩

end JsProof.Test262.ModuleDeferredComposition
