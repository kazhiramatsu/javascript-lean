import Test262ArrayIntrinsicStage
import FlowClassTagFile
import FlowLinearGuard
import FlowObjectAccept

/-!
A read used to resolve the saved Intrinsic must leave the whole
heap unchanged. The ordinary getter table records every invocation.
Keeping the length of that log fixed therefore suffices to exclude
effectful getters, without deciding equality of the full state.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V key)
open Test262.ObjectTag (World callback record objectCall)
open Test262.ObjectTag.TagFlow (Code plain plain_effect)
open Test262.ArrayIntrinsic (Reads)
open Flow.Linear (machine effect require require_iff)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
variable {h t : World} {i : ObjectId} {k : Key} {v : V}

theorem boxed_log {s : Values.Text}
    (got : objectCall h .call (.primitive (.text s)) = some (v,t)) :
    t.extra.events = h.extra.events ∧ ∀ j, ObjectTag.link t j = ObjectTag.link h j := by
  obtain ⟨r,ran,out⟩ := GeneratorMeta.unpack got
  have request : Assign.toObject (.primitive (.text s)) =
      Assign.ask (.box (.primitive (.text s))) := rfl
  change Assign.Plan.run ObjectTag.realm.ops h (Assign.toObject (.primitive (.text s))) = some r at ran
  rw [request,Assign.ask,Assign.Plan.run,Assign.Request.invoke] at ran
  generalize eq : ObjectTag.realm.ops.box h (.primitive (.text s)) = answer at ran
  cases answer with
  | none => cases ran
  | some reply =>
    obtain ⟨_,_,_,normal,_,_,slot,_⟩ := Assign.freshBox_effect eq
    obtain ⟨status,u⟩ := reply
    cases normal
    cases ran
    cases out
    have kept := congrArg ObjectTag.State.events slot
    refine ⟨kept,fun j => ?_⟩
    have dead := congrArg ObjectTag.State.revoked slot
    have links := congrArg ObjectTag.State.links slot
    change ObjectTag.link u j = _
    change u.extra.revoked = h.extra.revoked at dead
    change u.extra.links = h.extra.links at links
    rw [ObjectTag.link,ObjectTag.link,dead,links]

theorem invoked_log {fn : ObjectId} {r : V}
    (got : ObjectTag.invoke fn r [] h = some (.normal v,t)) :
    t.extra.events.length = h.extra.events.length + 1 ∧
    ∀ j, ObjectTag.link t j = ObjectTag.link h j := by
  rw [ObjectTag.invoke] at got
  cases builtin : fn == ObjectTag.iteratorGetter && ([] : List V).isEmpty with
  | true => rw [builtin] at got; cases got; exact ⟨rfl,fun _ => rfl⟩
  | false =>
    rw [builtin] at got
    obtain ⟨a,_,body⟩ := GeneratorMeta.unpack got
    cases a with
    | getter g =>
      cases g with
      | blank => cases body; exact ⟨rfl,fun _ => rfl⟩
      | fail => cases body
      | wrapped =>
        obtain ⟨⟨w,u⟩,made,last⟩ := GeneratorMeta.unpack body
        cases last
        obtain ⟨log,same⟩ := boxed_log made
        exact ⟨by rw [log]; rfl,same⟩
    | _ => cases body

theorem frame {r : V} (read : Get ObjectTag.call h i k r h.nodes.length (.normal v,t)) :
    (h = t ∨ t.extra.events.length = h.extra.events.length + 1) ∧
    ∀ j, ObjectTag.link t j = ObjectTag.link h j := by
  obtain ⟨_,_,found⟩ := read
  generalize Option.map Found.descriptor _ = d at found
  generalize status : (Objects.Completion.normal v,t) = out at found
  cases found with
  | absent | missing | data => cases status; exact ⟨.inl rfl,fun _ => rfl⟩
  | @getter fn =>
    rw [ObjectTag.call] at status
    cases chosen : ObjectTag.invoke fn r [] h with
    | none => rw [chosen] at status; cases status
    | some pair =>
      rw [chosen] at status
      have eq : (.normal v,t) = pair := status
      rw [← eq] at chosen
      obtain ⟨recorded,links⟩ := invoked_log chosen
      exact ⟨.inr recorded,links⟩

theorem unchanged (read : Get ObjectTag.call h i k (.object i) h.nodes.length (.normal v,t))
    (quiet : t.extra.events.length = h.extra.events.length) : h = t := by
  rcases (frame read).1 with same|recorded
  · exact same
  · exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (quiet.symm.trans recorded))

def probe (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h =>
    normal (plain i k (.object i)) fun w =>
      .read fun t => require (w = v ∧ t.extra.events.length = h.extra.events.length) (.done ())

theorem probe_iff : Runs machine (probe i k v) h () t ↔ Reads h i k v ∧ h = t := by
  rw [probe,Flow.Runs.read_iff,normal_iff]
  constructor
  · rintro ⟨w,u,got,check⟩
    rw [Flow.Runs.read_iff,require_iff] at check
    obtain ⟨⟨rfl,quiet⟩,done⟩ := check
    cases done
    rw [Flow.Linear.runs_iff,plain_effect] at got
    have read := Objects.get_iff.mpr got
    cases unchanged read quiet
    exact ⟨read,rfl⟩
  · rintro ⟨read,rfl⟩
    refine ⟨v,h,?_,Flow.Runs.read_iff.mpr (require_iff.mpr ⟨⟨rfl,rfl⟩,.done⟩)⟩
    rw [Flow.Linear.runs_iff,plain_effect]
    exact Objects.get_iff.mp read

end JsProof.JSCert.Registered.ArrayIntrinsicVM
