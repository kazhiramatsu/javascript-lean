import FlowReflect
import FlowClosure

/-!
Primitive operations may mutate the store, call arbitrary functions and
exit abruptly. They restore the caller's lexical frames and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Observation
variable {m : Module} {s : World} {A B : Type} {a : Exit A} {p : Action A}
  {k : A → Action B} {id : Nat} {v : Val}

theorem StableAt.done : StableAt m s (.done a) := by
  intro r t ran
  cases ran
  exact ⟨rfl,rfl⟩

theorem StableAt.blocked {why : String} : StableAt (A := A) m s (.blocked why) := by
  intro r t ran
  cases ran

theorem StableAt.read {f : World → Action A} (next : StableAt m s (f s)) :
    StableAt m s (.read f) := fun _ _ ran => next _ _ (Runs.read_iff.mp ran)

theorem StableAt.write {h : Heap} (next : StableAt m {s with heap := h} p) :
    StableAt m s (.write {s with heap := h} p) :=
  fun _ _ ran => next _ _ (Runs.write_iff.mp ran)

theorem StableAt.bind (first : StableAt m s p) (rest : ∀ x, Stable m (k x)) :
    StableAt m s (Act.bind p k) := by
  intro r t ran
  obtain ⟨z,u,left,right⟩ := Runs.bind_iff.mp ran
  have before := first z u left
  have after : t.frames = u.frames ∧ t.receiver = u.receiver := by
    cases z with
    | ok x => exact rest x u _ _ right
    | error e => exact StableAt.done (m := m) (s := u) (a := .error e) _ _ right
  exact ⟨after.1.trans before.1, after.2.trans before.2⟩

theorem Stable.intercept (m : Module) (i : Nat) (op : Intercept) :
    Stable m (.send (.intercept i op)) := by
  intro s r t ran
  have body := (Runs.send_iff.mp ran).2
  change Runs (system m) (expand m (.intercept i op)) s r t at body
  rw [expand] at body
  exact body.restore

theorem Stable.request (m : Module) (i : Nat) (v : Val) (args : List Val) :
    Stable m (.send (.invoke i v args)) := by
  intro s r t ran
  have body := (Runs.send_iff.mp ran).2
  change Runs (system m) (expand m (.invoke i v args)) s r t at body
  rw [expand] at body
  cases found : Module.functionAt m i with
  | some fn =>
    rw [found] at body
    exact body.restore
  | none =>
    rw [found] at body
    dsimp only at body
    cases builtin : Module.nativeAt m i with
    | some fn =>
      obtain ⟨name,method⟩ := fn
      rw [builtin] at body
      exact body.restore
    | none =>
      rw [builtin] at body
      have result := Runs.read_iff.mp body
      cases hit : closureAt s.heap i with
      | some fn =>
        rw [hit] at result
        exact Runs.closure_restore result
      | none =>
        rw [hit] at result
        dsimp only at result
        cases bound : boundAt s.heap i with
        | some b => rw [bound] at result; exact result.restore
        | none =>
          rw [bound] at result
          dsimp only at result
          split at result
          · cases result; exact ⟨rfl,rfl⟩
          · cases result

theorem Stable.invoke (m : Module) (f r : Val) (args : List Val) :
    Stable m (Act.invoke f r args) := by
  cases f with
  | object i => exact request m i r args
  | _ => intro s; exact .done

theorem Stable.own (m : Module) (i : Nat) (d : Objects.Descriptor) :
    Stable m (Act.readOwn i d) := by
  cases d with
  | data => intro s; exact .done
  | accessor g _ _ _ =>
    cases g with
    | none => intro s; exact .done
    | some fn => exact request m fn _ _

theorem Stable.miss (m : Module) (s : World) (i : Nat) (key : Key) :
    StableAt m s (Act.readMissing m s i key) := by
  unfold Act.readMissing Act.rootMethod
  repeat' first | exact StableAt.done | exact StableAt.blocked | split

theorem Stable.extra (m : Module) (s : World) (i : Nat) (key : Key) :
    StableAt m s (Act.readExtra m s.heap i key (.object i)) := by
  unfold Act.readExtra
  split
  · exact Stable.own m i _ s
  · exact .done
  · exact .blocked

theorem Stable.get (m : Module) (i : Nat) (key : Key) :
    Stable m (Act.readAt m i key) := by
  intro s
  unfold Act.readAt Act.inheritedMethod
  apply StableAt.read
  cases Proxy.readBarrier m s.heap i key with
  | some p => exact Stable.intercept m p _ s
  | none =>
    dsimp only
    repeat' first | exact StableAt.done | exact StableAt.blocked | exact Stable.miss m s i key |
      exact Stable.extra m s i key | exact Stable.own m _ _ s | split

theorem Stable.has (m : Module) (i : Nat) (key : Key) :
    Stable m (Callback.has i key) := by
  intro s
  unfold Callback.has
  apply StableAt.read
  cases Proxy.barrier s.heap i key with
  | some p => exact (intercept m p _ s).bind fun _ _ => .done
  | none =>
    dsimp only
    split
    · exact .blocked
    · exact .done

theorem Stable.number (m : Module) (x : Val) : Stable m (ArrayStore.asNumber x) := by
  intro s
  unfold ArrayStore.asNumber
  cases numericValue x with
  | none => exact .blocked
  | some r =>
    cases r with
    | error => exact .done
    | ok v =>
      cases v with
      | primitive d => cases d <;> exact .done
      | _ => exact .done

theorem Stable.convert (m : Module) (x : Val) : Stable m (Callback.convert x) :=
  fun s => (number m x s).bind fun _ _ => .done

theorem Stable.box (m : Module) (v : Val) : Stable m (Callback.box v) := by
  intro s
  cases v with
  | object => exact .done
  | symbol => exact .blocked
  | primitive d => cases d <;> first | exact StableAt.done | exact StableAt.blocked

theorem Stable.brand (m : Module) (s : World) (i : Nat) :
    StableAt m s (Proxy.array s.heap i) := by
  unfold Proxy.array Act.lift
  split
  · exact .blocked
  · exact .done

theorem Stable.species (m : Module) (i : Nat) : Stable m (Callback.species m i) := by
  intro s
  unfold Callback.species
  apply StableAt.read
  split
  · apply StableAt.bind (brand m s i)
    intro arr t
    split
    · exact .done
    · apply StableAt.bind (get m i _ t)
      intro v u
      cases v with
      | primitive p => cases p <;> exact .done
      | symbol => exact .done
      | object => exact .blocked
  split
  · exact .done
  · split
    · exact .blocked
    · apply StableAt.bind (own m _ _ _)
      intro x t
      cases x with
      | primitive d => cases d <;> exact .done
      | symbol => exact .done
      | object => exact .blocked
    · dsimp only
      split
      · exact .done
      · exact .blocked

theorem Stable.allocate (m : Module) (i n : Nat) : Stable m (Callback.allocate m i n) := by
  intro s
  apply StableAt.bind (species m i s)
  intro _ u
  rw [ArrayStore.allocate]
  split
  · exact .read (.write .done)
  · exact .done

theorem Stable.store (m : Module) (s : World) (i : Nat) (r : Bool × Objects.Object) :
    StableAt m s (ArrayStore.store s i r) := by
  unfold ArrayStore.store
  apply StableAt.write
  split <;> exact .done

theorem Stable.create (m : Module) (i k : Nat) (x : Val) :
    Stable m (ArrayStore.create i k x) := by
  intro s
  unfold ArrayStore.create ArrayStore.install
  apply StableAt.read
  unfold ArrayStore.modify
  split
  · exact .blocked
  · split
    · exact .blocked
    · split
      · unfold ArrayStore.resize
        dsimp only
        unfold ArrayStore.asNumber
        cases numericValue x with
        | none => exact .blocked
        | some r =>
          cases r with
          | error => exact .done
          | ok v =>
            cases v with
            | primitive d =>
              cases d with
              | number number =>
                dsimp only [Act.bind,Act.pure,Plan.bind]
                split
                · exact .done
                · exact store m s _ _
              | _ => exact .done
            | _ => exact .done
      · exact store m s _ _

end JsProof.Flow.Observation
