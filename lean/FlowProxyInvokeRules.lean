import FlowProxyInvariants
import FlowClosure

/-!
Callable proxy links are mutable. The existence of an internal method
is permanent. The closure slot dispatches the method without carrying
a second copy of the target or handler. This also covers proxy targets
that were already revoked when wrapped.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Proxies.Forward (Arguments)

variable {m : Module} {h : Heap} {p : Pair} {i f owner target nt : Nat}
  {sys : Machine} {s u t : World} {self : Val} {args : List Val} {out : Reply}

theorem attached (h : Heap) (p : Pair) (ctor : Bool) :
    link (attach h p ctor) h.nodes.length = .live p ∧
      closureAt (attach h p ctor) h.nodes.length = some (wrapper h.nodes.length ctor) := by
  refine ⟨Revoke.allocated h p,?_⟩
  change Slots.findClosure _ ((_,_) :: _) = _
  rw [Slots.findClosure,ite_eq_left rfl]

theorem method_slot {ctor : Bool} (fresh : Module.callableAt m i = none)
    (entry : closureAt h i = some (wrapper i ctor)) :
    enabled m h i = true ∧ Construction.classify m h i =
      (if ctor then .derived else .other) := by
  obtain ⟨fn,native⟩ := Module.dynamic fresh
  constructor
  · rw [enabled,Module.callableIn,fresh,entry]
    rfl
  · rw [Construction.classify,fn,native,entry]
    rfl

theorem keep_methods (ctor : Bool) (p : Pair)
    (fresh : Module.callableAt m h.nodes.length = none) :
    let id := h.nodes.length
    let next := clear (attach h p ctor) id
    link next id = .revoked ∧ enabled m next id = true ∧
      Construction.classify m next id = (if ctor then .derived else .other) :=
  ⟨(Revoke.cleared (attached h p ctor).1).1,
    method_slot (h := clear (attach h p ctor) h.nodes.length) fresh (attached h p ctor).2⟩

theorem wrap_constructor {r : Construction.Route}
    (fn : enabled m h p.target = true)
    (ctor : Construction.resolve m h p.target p.target = some (.ok r)) :
    allocate m h p = some (attach h p true) := by
  rw [allocate,ite_eq_left fn,ctor]

theorem wrap_function (fn : enabled m h p.target = true)
    (plain : Construction.resolve m h p.target p.target = some (.error .typeError)) :
    allocate m h p = some (attach h p false) := by
  rw [allocate,ite_eq_left fn,plain]

theorem revoked_apply (off : link s.heap i = .revoked) :
    Runs sys (invoke m i self args) s (.error .typeError) s :=
  (Revoke.disabled off m (key "apply") i).aborted

theorem revoked_construct (off : link s.heap i = .revoked) :
    Runs sys (construct m i nt args) s (.error .typeError) s :=
  (Revoke.disabled off m (key "construct") i).aborted

theorem argument_surface (m : Module) (h : Heap)
    (small : args.length ≤ Objects.Arrays.maxLength) :
    let t := argumentsHeap m h args
    Arguments h (Module.arrayProto m) args h.nodes.length t ∧
      isArray t h.nodes.length = true ∧ t.extra.proxies = h.extra.proxies ∧
      t.extra.closures = h.extra.closures ∧ t.extra.cells = h.extra.cells := by
  refine ⟨Objects.Proxies.Forward.arguments h (Module.arrayProto m) args small,?_,rfl,rfl,rfl⟩
  change List.contains (_ :: _) _ = _
  rw [List.contains_cons]
  change (decide (h.nodes.length = h.nodes.length) || _) = _
  rw [decide_eq_true rfl]
  rfl

theorem with_arguments_iff {next : Nat → Action Val}
    (small : args.length ≤ Objects.Arrays.maxLength) :
    Runs sys (withArguments m args next) u out t ↔
      Runs sys (next u.heap.nodes.length) {u with heap := argumentsHeap m u.heap args} out t := by
  rw [withArguments,ite_eq_left small,Runs.read_iff,Runs.write_iff]

theorem apply_iff
    (path : Runs sys (route m (key "apply") (i+1) i) s (.ok (.trap f owner target)) u)
    (small : args.length ≤ Objects.Arrays.maxLength) :
    Runs sys (invoke m i self args) s out t ↔
      Runs sys (trap f owner target [self,.object u.heap.nodes.length])
        {u with heap := argumentsHeap m u.heap args} out t := by
  rw [invoke,through_trap path,callTrap,with_arguments_iff small]

theorem build_iff
    (path : Runs sys (route m (key "construct") (i+1) i) s (.ok (.trap f owner target)) u)
    (small : args.length ≤ Objects.Arrays.maxLength) :
    Runs sys (construct m i nt args) s out t ↔
      Runs sys (Act.bind (trap f owner target [.object u.heap.nodes.length,.object nt]) objectOnly)
        {u with heap := argumentsHeap m u.heap args} out t := by
  rw [construct,through_trap path,buildTrap,with_arguments_iff small]

theorem primitive_after_trap {v : Values.Datum}
    (path : Runs sys (route m (key "construct") (i+1) i) s (.ok (.trap f owner target)) u)
    (small : args.length ≤ Objects.Arrays.maxLength)
    (returned : Runs sys (trap f owner target [.object u.heap.nodes.length,.object nt])
      {u with heap := argumentsHeap m u.heap args} (.ok (.primitive v)) t) :
    Runs sys (construct m i nt args) s (.error .typeError) t := by
  rw [build_iff path small]
  exact returned.thenDo .done

end JsProof.Flow.Proxy
