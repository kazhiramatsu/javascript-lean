import FlowProxyRevocation

/-!
Internal observations of ordinary user-created targets. No assumption is
made about their properties before a trap. Each fact below applies at
the point where the corresponding internal method is actually called.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object Descriptor)
open Objects.Proxies.Forward (Endpoint)

structure Target (m : Module) (h : Heap) (i : Nat) (o : Object) : Prop where
  node : h.node i = some o
  plain : link h i = .ordinary
  known : errorAt h i = none
  complete : Module.opaqueFunction m h i = false
  user : i ≠ 0
  array : i ≠ Module.arrayProto m

variable {sys : Machine} {s t u : World} {i : Nat} {m : Module}
  {o : Object} {name : Key} {A B : Type} {out : Exit B}
  {p : Action A} {v : A} {k : A → Action B}

theorem after_ok (first : Runs sys p s (.ok v) u) :
    Runs sys (Act.bind p k) s out t ↔ Runs sys (k v) u out t := by
  refine ⟨?_,fun next => first.thenDo next⟩
  intro ran
  obtain ⟨_,_,step,next⟩ := Runs.bind_iff.mp ran
  obtain ⟨rfl,rfl⟩ := step.deterministic first
  exact next

theorem ordinary_route_run (ok : link s.heap i = .ordinary) (n : Nat) :
    Runs sys (route m name (n+1) i) s (.ok (.ordinary i)) s := by
  rw [route,Runs.read_iff,links,ok]
  exact .done

theorem direct_iff {direct : Nat → Action B} {trapped : Nat → Nat → Nat → Action B}
    (ok : link s.heap i = .ordinary) :
    Runs sys (through m i name direct trapped) s out t ↔ Runs sys (direct i) s out t := by
  unfold through
  exact after_ok (ordinary_route_run ok i)

theorem Target.regular (base : Target m s.heap i o) : exotic s.heap i = false := by
  rw [exotic,linked,base.plain,base.known]
  rfl

theorem Target.visible (base : Target m s.heap i o) (key : Key) :
    Proxy.visible m i key = true := by
  rw [Proxy.visible,decide_eq_false base.user,decide_eq_false base.array]
  rfl

theorem Target.dynamic (base : Target m h i o) : Module.callableAt m i = none := by
  have complete := base.complete
  cases found : Module.callableAt m i with
  | none => rfl
  | some fn =>
    rw [Module.opaqueFunction,Module.callableIn,found] at complete
    cases complete

theorem Target.own (base : Target m s.heap i o) (key : Key) :
    Runs sys (Proxy.own m i key) s (.ok (o.own key)) s := by
  rw [Proxy.own,ownFrom,direct_iff base.plain,ownDirect,ite_eq_left (base.visible key),base.dynamic,
    Runs.read_iff,base.known]
  rw [Transfer.inspect,Runs.read_iff,base.regular,base.complete,base.node]
  exact .done

theorem Target.keys (base : Target m s.heap i o) (n : Nat) :
    Runs sys (keysFrom m (n+1) i) s (.ok o.ownKeys) s := by
  rw [keysFrom,direct_iff base.plain,enumerate,decide_eq_false base.user,decide_eq_false base.array]
  change Runs sys (Transfer.inspect m i (·.ownKeys)) s _ _
  rw [Transfer.inspect,Runs.read_iff,base.regular,base.complete,base.node]
  exact .done

theorem Target.flexible (base : Target m s.heap i o) :
    Runs sys (openCheck i) s (.ok o.extensible) s := by
  rw [openCheck,Runs.read_iff,base.regular]
  change Runs sys (onNode i _) s _ _
  rw [onNode,Runs.read_iff,base.node]
  exact .done

def fixed (o : Object) (ks : List Key) :=
  ks.filter fun key => (o.own key).any (fun d => !d.configurable)

theorem Target.required (base : Target m s.heap i o) (ks : List Key) :
    Runs sys (Proxy.required m i ks) s (.ok (fixed o ks)) s := by
  induction ks with
  | nil => exact .done
  | cons key ks ih =>
    rw [Proxy.required,after_ok (base.own key),after_ok ih]
    unfold fixed
    rw [List.filter_cons]
    split <;> exact .done

end JsProof.Flow.Proxy
