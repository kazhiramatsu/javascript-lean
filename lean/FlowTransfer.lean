import FlowEffects

/-!
A derivation for each actual request of Object.assign. Completed requests
pass the resulting world to the rest of the copy. Abrupt requests have
no continuation. In particular earlier writes survive a later exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

variable {m : Module} {sys : Machine} {s u t : World} {out : Reply}

theorem Runs.objectMethod {method : ObjectMethod} {es : List Expr} {vs : List Val}
    (intrinsic : Module.reference m s "Object" = none)
    (args : Runs sys (arguments m es) s (.ok vs) u)
    (call : Runs sys (Act.intrinsicCall m method vs) u out t) :
    Runs sys (eval m (.objectCall method es)) s out t := by
  have hit : Runs sys (objectCall m method (arguments m es)) s out t := by
    rw [objectCall]
    apply Runs.read
    rw [intrinsic]
    exact args.thenDo call
  cases out with
  | ok _ =>
    apply Runs.value
    exact hit.rvalue
  | error err =>
    change Runs sys (force m (JsProof.Flow.rvalue (objectCall m method (arguments m es)))) s _ t
    rw [force,Act.bind,JsProof.Flow.rvalue,Act.bind]
    refine Runs.bind (a := .error err) (u := t) ?_ .done
    exact hit.bind .done

namespace Transfer

variable {A B : Type} {x : Val} {vs : List Val}
  {p : Objects.Assign.Plan A} {result : Exit A}

/-- Retain the typed request tree produced by the independent Test262
model. A write throws on refusal, so a successful write answers true. -/
inductive Steps (m : Module) (sys : Machine) :
    Objects.Assign.Plan A → World → Exit A → World → Prop where
  | done {s : World} {a : A} : Steps m sys (.done a) s (.ok a) s
  | typeError {s : World} : Steps m sys .typeError s (.error .typeError) s
  | abrupt {s t : World} {B : Type} {r : Objects.Assign.Request B} {k : B → Objects.Assign.Plan A} :
      Runs sys (perform m r) s (.error err) t →
      Steps m sys (.step r k) s (.error err) t
  | next {s u t : World} {B : Type} {v : B} {z : Exit A} {r : Objects.Assign.Request B} {k : B → Objects.Assign.Plan A} :
      Runs sys (perform m r) s (.ok v) u → Steps m sys (k v) u z t →
      Steps m sys (.step r k) s z t

theorem execute_iff :
    Runs sys (execute m p) s result t ↔ Steps m sys p s result t := by
  constructor
  · induction p generalizing s t result with
    | done a =>
      intro ran
      cases ran
      exact .done
    | typeError =>
      intro ran
      cases ran
      exact .typeError
    | step req k ih =>
      rw [execute,Act.bind]
      intro ran
      obtain ⟨err|v,w,first,rest⟩ := Runs.bind_iff.mp ran
      · cases rest
        exact .abrupt first
      · exact .next first (ih v rest)
  · intro ran
    induction ran with
    | done | typeError => exact .done
    | abrupt hit =>
      rw [execute,Act.bind]
      exact hit.bind .done
    | next hit _ ih =>
      rw [execute]
      exact hit.thenDo ih

theorem assign_iff :
    Runs sys (assign m x vs) s out t ↔
      acceptsTarget x = true ∧ Steps m sys (Objects.Assign.program x vs) s out t := by
  unfold assign
  split
  next ok => exact ⟨fun run => ⟨ok,execute_iff.mp run⟩,fun pair => execute_iff.mpr pair.2⟩
  next bad => exact ⟨(fun run => by cases run),fun pair => False.elim (bad pair.1)⟩

theorem source_box {o : Objects.Object} (wrapped : Objects.Assign.wrapper (fun _ => none) x = some o) :
    Runs sys (perform m (.box x)) s (.ok s.heap.nodes.length)
      {s with heap := (s.heap.allocate o).2} ∧
    s.heap.node s.heap.nodes.length = none ∧
    (s.heap.allocate o).2.node s.heap.nodes.length = some o ∧
    ∀ j old, s.heap.node j = some old → (s.heap.allocate o).2.node j = some old := by
  rw [perform,sourceBox,wrapped]
  exact ⟨.read (.write .done),s.heap.allocate_fresh o,s.heap.node_allocate o,
    fun _ _ hit => Objects.Heap.allocate_preserves hit o⟩

/-- An ordinary source snapshots its keys exactly once. A descriptor
lookup is a separate request against the then-current heap. -/
theorem keys {i : Nat} {o : Objects.Object}
    (ordinary : Module.callableIn m s.heap i = none) (regular : Proxy.exotic s.heap i = false)
    (node : s.heap.node i = some o) :
    Runs sys (perform m (.keys i)) s (.ok o.ownKeys) s := by
  rw [perform]
  apply Runs.read
  simp only [regular,Bool.false_eq_true,↓reduceIte]
  rw [inspect]
  apply Runs.read
  rw [regular,Module.opaqueFunction,ordinary,node]
  exact .done

theorem own {i : Nat} {o : Objects.Object}
    (ordinary : Module.callableIn m s.heap i = none) (regular : Proxy.exotic s.heap i = false)
    (node : s.heap.node i = some o) (k : Key) :
    Runs sys (perform m (.own i k)) s (.ok (o.own k)) s := by
  rw [perform]
  apply Runs.read
  simp only [regular,Bool.false_eq_true,↓reduceIte]
  rw [inspect]
  apply Runs.read
  rw [regular,Module.opaqueFunction,ordinary,node]
  exact .done

theorem write {i : Nat} {k : Key} {v : Val}
    (written : Runs sys (Act.writeAt m i k v) s (.ok v) t) :
    Runs sys (perform m (.write i k v)) s (.ok true) t := by
  rw [perform]
  exact written.thenDo .done

theorem write_error {i : Nat} {k : Key} {v : Val} {err : Abrupt}
    (written : Runs sys (Act.writeAt m i k v) s (.error err) t) :
    Runs sys (perform m (.write i k v)) s (.error err) t := by
  rw [perform,Act.bind]
  exact written.bind .done

end Transfer
end JsProof.Flow
