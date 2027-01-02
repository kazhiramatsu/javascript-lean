import JModelRealmRun

/-!
Identify the constructor responsible for a particular event inside an
arbitrary program. Reassigning the target's prototype affects the next
construction even when the invoked constructor is from a different realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RealmConstructor
open Test262 Test262.ProtoRealm
open GeneratorMeta (V key)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch require require_iff)
variable {s t u : ProtoRealm.World} {actor : Actor} {p : ProtoRealm.Plan}
  {x : String} {c : ProtoRealm.Command} {cs xs ys : List ProtoRealm.Command}
  {es fs gs : List ProtoRealm.Event}

variable {dest : Destination} {op : ProtoRealm.Operation} {expected : ProtoRealm.Expected}
  {ctor observed name : String} {args : Argument} {value : ProtoRealm.Input}

theorem event {e : ProtoRealm.Event}
    (run : Runs machine (program cs) s es t) (member : e ∈ es) :
    e.Valid ∧ s.next ≤ e.product.identity := (ran_iff.mp run).sequence.event member

theorem distinct {e later : ProtoRealm.Event}
    (run : Runs machine (program cs) s (e :: es) t) (member : later ∈ es) :
    e.product.identity < later.product.identity := (ran_iff.mp run).sequence.distinct member

theorem reflect
    (ran : Runs machine (program
      (xs ++ .compare dest x (.reflect name args) ctor observed expected :: ys)) s es t) :
    ∃ left h e w right f a, Runs machine (program xs) s left h ∧
      h.callee name = some f ∧ h.inputs args = some a ∧ Ready f a e.product.plan ∧
      w.get observed = some (.product e.product) ∧ w.expected expected = some e.product.parent ∧
      (∀ call, Select call e.actor f.fallback e.product.parent) ∧
      Runs machine (program ys) w right t ∧ es = left ++ e :: right := by
  obtain ⟨left,h,events,w,right,first,one,last,eq⟩ := EventSeries.focus.mp ran
  have act := step_iff.mp one
  cases act with
  | compare active prepared made saved actual want =>
    obtain ⟨f,a,callee,input,ready,held,resolved,selected⟩ :=
      reflected (.compare active prepared made saved actual want)
    exact ⟨left,h,_,w,right,f,a,first,callee,input,ready,held,resolved,selected,last,eq⟩

theorem target_after (active : s.newTarget ctor = some actor) (v : V) :
    (s.changed actor v).newTarget ctor = some (actor.update v) := by
  rw [ProtoRealm.World.newTarget] at active ⊢
  have eq : (s.changed actor v).get ctor = s.get ctor := rfl
  rw [eq]
  cases hit : s.get ctor with
  | none => rw [hit] at active; cases active
  | some k =>
    rw [hit] at active
    cases k <;> first | rfl | cases active

theorem reassigned (active : s.newTarget ctor = some actor)
    (run : Runs machine (program [.assign ctor value,.compare dest x op ctor observed expected])
      s es t) :
    ∃ e, es = [e] ∧ e.actor = actor.update (value.value s.next) ∧
      e.product.identity = s.next+1 ∧ e.Valid ∧ t.next = s.next+2 := by
  obtain ⟨_,_,_,one,more,rfl⟩ := EventSeries.cons.mp run
  cases step_iff.mp one with
  | assign earlier _ =>
    cases active.symm.trans earlier
    obtain ⟨_,_,_,two,last,rfl⟩ := EventSeries.cons.mp more
    obtain ⟨rfl,rfl⟩ := EventSeries.nil.mp last
    cases step_iff.mp two with
    | compare selected _ made saved _ _ =>
      cases (target_after active (value.value s.next)).symm.trans selected
      cases made with
      | result choose => exact ⟨_,rfl,rfl,rfl,choose,(bound saved).2.1⟩

theorem chosen {e : ProtoRealm.Event} (ok : e.Valid) :
    e.product.parent = e.actor.choose e.product.plan.fallback :=
  ((ProtoRealm.select_iff silent).mpr (ok silent)).symm

theorem replacement {id : Objects.ObjectId} (active : s.newTarget ctor = some actor)
    (provided : value.value s.next = .object id)
    (run : Runs machine (program [.assign ctor value,.compare dest x op ctor observed expected])
      s es t) :
    ∃ e, es = [e] ∧ e.product.parent = .supplied id := by
  obtain ⟨e,events,who,_,valid,_⟩ := reassigned active run
  exact ⟨e,events,by rw [chosen valid,who,provided]; rfl⟩

theorem fallback (active : s.newTarget ctor = some actor)
    (primitive : NonObject (value.value s.next))
    (run : Runs machine (program [.assign ctor value,.compare dest x op ctor observed expected])
      s es t) :
    ∃ e, es = [e] ∧ e.product.parent = .intrinsic actor.realm e.product.plan.fallback := by
  obtain ⟨e,events,who,_,valid,_⟩ := reassigned active run
  exact ⟨e,events,by rw [chosen valid,who,fallback_all _ primitive]⟩

end JsProof.JSCert.Registered.RealmConstructor
