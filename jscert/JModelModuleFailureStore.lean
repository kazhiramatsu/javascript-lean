import JModelModuleFailureQueue
import FlowModuleDeferredCache

/-!
Forcing a rejected deferred module retains the original thrown object
even after allocating a separate comparison value. Model repeated
property access with the guarded cache machine. A warm hit can never
dispatch a replacement module body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureStore
open Test262 Test262.ModuleFailure
open ModuleDeferredComposition (guarded force guarded_handles force_iff)
open Flow.Linear (machine)
open Flow (Runs)
open Objects (ObjectId)

variable {p : ModuleFailure.Program} {s u : ModuleFailure.Store} {id : ObjectId} {t : Cache}

def request (k : ModuleNamespace.Key) :
    ModuleDeferredComposition.Program ModuleFailure.Store ObjectId (Except ObjectId Unit) :=
  match ModuleDeferred.mapped k with
  | none => .done (.ok ())
  | some _ => force

theorem request_iff {k f c v} :
    Runs (guarded f) (request k) c v t ↔ demand k f c = (v,t) := by
  rw [request,demand]
  cases ModuleDeferred.mapped k with
  | none => rw [Flow.Runs.done_iff,Prod.mk.injEq]
  | some => exact force_iff (guarded_handles f)

def Retained (p : ModuleFailure.Program) (s : ModuleFailure.Store) (id : ObjectId) (t : Cache) :=
  Runs (guarded (ModuleFailure.raise p.thrown)) force ⟨s,none⟩ (.error id) t ∧
  s.node id = none ∧ t.state.node id = some p.thrown.record ∧
  p.thrown.record.own p.thrown.key = some (.fresh p.thrown.payload)

theorem retained_iff (linked : Linked p) : Retained p s id t ↔ Thrown p s id t := by
  rw [Retained,force_iff (guarded_handles _)]
  constructor
  · rintro ⟨run,fresh,object,field⟩
    exact ⟨(first_step linked _ _).trans run,fresh,object,field,
      (ModuleDeferred.memoized run).1,fun other h => rethrow linked.trigger run h other⟩
  · intro h
    exact ⟨(first_step linked _ _).symm.trans h.enters,h.fresh,h.object,h.property⟩

theorem recorded (linked : Linked p) (kept : Retained p s id t)
    (other : ModuleDeferred.Body ModuleFailure.Store ObjectId) (u : ModuleFailure.Store) :
    Runs (guarded other) (request (.name p.entry.key)) {t with state := u}
      (.error id) {t with state := u} :=
  request_iff.mpr (((retained_iff linked).mp kept).propagates other u)

def create (e : ModuleFailure.Literal) : Flow.Linear.Code ModuleFailure.Store ObjectId :=
  .action (fun s => some (s.allocate e.record)) "missing comparison object"

def Compared (e : ModuleFailure.Literal) (id : ObjectId) (s : ModuleFailure.Store) :
    Origin → ModuleFailure.Store → Prop
  | .twice ..,u => s.node id = some e.record ∧
    ∃ fresh, Runs machine (create e) s fresh u ∧ u.node fresh = some e.record ∧ fresh ≠ id
  | .early ..,u =>
    u = s ∧ (s.node id).bind (·.own e.key) = some (.fresh e.payload) ∧
      ∃ q, Runs machine (FailureQueue.catchImport id) {} id q ∧ FailureQueue.Final q
  | .late ..,u =>
    u = s ∧ (s.node id).bind (·.own e.key) = some (.fresh e.payload) ∧
      ∃ q t, Runs machine (FailureQueue.catchImport id) {} id q ∧
        Runs machine (FailureQueue.forward s.nodes.length) q s.nodes.length t ∧ FailureQueue.Final t

theorem compared_iff {e o} : Compared e id s o u ↔ Delivery e id s o u := by
  constructor
  · intro h
    cases o with
    | twice =>
      obtain ⟨live,fresh,make,node,ne⟩ := h
      have pair : s.allocate e.record = (fresh,u) := Option.some.inj (Runs.action_iff.mp make)
      have a := congrArg Prod.fst pair
      have b := congrArg Prod.snd pair
      change (s.allocate e.record).1 = fresh at a
      change (s.allocate e.record).2 = u at b
      subst fresh u
      exact .direct live node ne
    | early =>
      obtain ⟨rfl,lookup,run⟩ := h
      exact .early lookup ((FailureQueue.check_iff (FailureQueue.caught id)).mp run)
    | late =>
      obtain ⟨rfl,lookup,run⟩ := h
      exact .late lookup (FailureQueue.wrapper_iff.mp run)
  · intro h
    cases h with
    | direct live node ne => exact ⟨live,_,Runs.action_iff.mpr rfl,node,ne⟩
    | early lookup job =>
      exact ⟨rfl,lookup,(FailureQueue.check_iff (FailureQueue.caught id)).mpr job⟩
    | late lookup job => exact ⟨rfl,lookup,FailureQueue.wrapper_iff.mpr job⟩

end JsProof.JSCert.Registered.FailureStore
