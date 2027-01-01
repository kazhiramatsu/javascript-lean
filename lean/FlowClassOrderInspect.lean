import FlowClassOrderInstall
import FlowClassComputedSet
import Test262ComputedOrderObserve

/-! Key enumeration selects the constructor or its linked prototype.
    Instance reads instead allocate a new receiver on every access. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}
open Classes.ComputedFlow (access access_iff)

def receiver (f : Frame) : ProgramStep ObjectId :=
  if f.site = .instance then
    (access f.ctor Classes.WithComputed.prototypeKey .get).bind fun
      | .object proto => fresh {prototype := some proto}
      | _ => .blocked "constructor prototype not an object"
  else .done f.ctor

theorem receiver_iff {id} :
    Runs machine (receiver f) h id t ↔ f.receiver h = some (id,t) := by
  rw [receiver,Frame.receiver]
  split
  · rw [Runs.bind_iff]
    constructor
    · rintro ⟨value,_,read,more⟩
      cases value with
      | object i =>
        obtain eq := Runs.action_iff.mp more
        exact repack (access_iff.mp read) eq
      | _ => cases more
    · intro ok
      obtain ⟨⟨tag,_⟩,accessed,last⟩ := unpack ok
      cases tag with
      | normal v =>
        cases v with
        | object => exact ⟨_,_,access_iff.mpr accessed,Runs.action_iff.mpr last⟩
        | _ => cases last
      | _ => cases last
  · rw [Runs.done_iff]
    change _ ↔ some (f.ctor,h) = some (id,t)
    rw [Option.some.injEq,pair_iff]

def keys (target : ObjectId) (q : Query) : ProgramStep (List Key) :=
  fetch (fun h => h.node target) fun obj =>
  (.done obj.ownKeys : ProgramStep (List Key)).bind fun list =>
  .done (list.filter (q.select obj))

def inspect (f : Frame) (q : Query) :=
  if f.site = .instance then
    fetch (fun h => Classes.WithComputed.linked h ⟨f.ctor,f.proto,[]⟩) fun proto =>
    if proto = f.proto then keys f.target q else .blocked "different prototype"
  else keys f.target q

theorem keys_iff {target q ks} :
    Runs machine (keys target q) h ks t ↔
      (∃ o, h.node target = some o ∧ q.values o = ks) ∧ h = t := by
  rw [keys,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨_,_,list,last⟩ := Runs.bind_iff.mp more
    cases list
    cases last
    exact ⟨⟨_,found,rfl⟩,rfl⟩
  · rintro ⟨⟨_,found,rfl⟩,rfl⟩
    exact ⟨_,found,Runs.bind_iff.mpr ⟨_,_,.done ..,.done ..⟩⟩

theorem inspect_iff {q ks} :
    Runs machine (inspect f q) h ks t ↔ f.inspect h q = some ks ∧ h = t := by
  rw [inspect,Frame.inspect]
  split
  · rw [fetch,Runs.read_iff,choose_iff]
    constructor
    · rintro ⟨proto,found,more⟩
      split at more
      · rename_i eq
        obtain ⟨⟨_,obj,rfl⟩,rfl⟩ := keys_iff.mp more
        exact ⟨repack found (repack (a := ()) (by simp [guard,eq]) (repack obj rfl)),rfl⟩
      · cases more
    · rintro ⟨computed,rfl⟩
      obtain ⟨proto,found,more⟩ := unpack computed
      obtain ⟨_,tested,more⟩ := unpack more
      obtain ⟨_,obj,last⟩ := unpack more
      cases last
      refine ⟨proto,found,?_⟩
      split
      · exact keys_iff.mpr ⟨⟨_,obj,rfl⟩,rfl⟩
      · rename_i no
        simp [guard,no] at tested
  · rw [keys_iff]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨_,obj,rfl⟩
      exact repack obj rfl
    · intro computed
      obtain ⟨_,obj,last⟩ := unpack computed
      cases last
      exact ⟨_,obj,rfl⟩

end JsProof.Test262.ComputedOrder.OrderFlow
