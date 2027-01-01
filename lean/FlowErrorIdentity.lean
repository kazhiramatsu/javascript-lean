import FlowErrorRules
import FlowEffects
import ObjectErrorRealm

/-!
A native catch in the initial realm reads the actual constructor back
through its prototype. The independent two-realm Test262 identity test
uses different object numbers. Match constructors by their allocation
and realm, without identifying any of those raw addresses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Errors
open Objects (Search)
open Objects.ErrorRealm (Tag Fault Catch Origin)

def implicitAt (m : Module) (k : ErrorKind) : Heap :=
  allocate (Module.initial m).heap (Module.errorProto m k) true

def site (m : Module) := (Module.initial m).heap.nodes.length

theorem owner (m : Module) (k : ErrorKind) :
    (Module.errorPrototype m k).own (key "constructor") =
      some (.data (.object (Module.errorId m k)) true false true) := by
  cases k <;> rfl

variable {m : Module} {k : ErrorKind}

theorem node (m : Module) (k : ErrorKind) :
    (implicitAt m k).node (site m) = some {prototype := some (Module.errorProto m k)} :=
  (fresh _ _ _).2.1

theorem parent (m : Module) (k : ErrorKind) :
    (implicitAt m k).node (Module.errorProto m k) = some (Module.errorPrototype m k) :=
  preserves (Module.initial_error_prototype m k)

theorem clean (m : Module) (k : ErrorKind) (i : Nat) :
    Proxy.stops (implicitAt m k) i (key "constructor") = false := by
  unfold Proxy.stops diagnostics
  cases errorAt (implicitAt m k) i with
  | none => rfl
  | some b => cases b <;> rfl

theorem lookup (m : Module) (k : ErrorKind) (n : Nat) :
    Search (implicitAt m k) (site m) (key "constructor") (n+2)
      (some ⟨Module.errorProto m k,.data (.object (Module.errorId m k)) true false true⟩) :=
  .parent (node m k) rfl rfl (.own (parent m k) (owner m k))

theorem depth (m : Module) (k : ErrorKind) :
    ∃ n, (implicitAt m k).nodes.length = n+2 := by
  change ∃ n, ((Module.initial m).heap.nodes ++ [({prototype := some (Module.errorProto m k)} : Objects.Object)]).length = n + 2
  rw [List.length_append,List.length_singleton,Module.initial_length]
  exact ⟨_,rfl⟩

theorem clear (m : Module) (k : ErrorKind) :
    Proxy.barrier (implicitAt m k) (site m) (key "constructor") = none := by
  obtain ⟨n,eq⟩ := depth m k
  rw [Proxy.barrier,eq,Proxy.findParent,clean,node]
  dsimp only
  rw [Proxy.findParent,clean,parent]
  dsimp only
  rw [owner]
  simp only [Bool.false_eq_true,ite_false,Option.isSome_some,Bool.true_or,ite_true,ite_self]

theorem uncallable (m : Module) (k : ErrorKind) :
    Module.callableIn m (implicitAt m k) (site m) = none := by
  have fresh : Module.arrayProto m ≤ site m := by
    rw [site,Module.initial_length]
    exact Nat.le_succ _
  rw [Module.callableIn,Module.past_builtins fresh]
  rfl

theorem reads {sys : Machine} {s : World} (same : s.heap = implicitAt m k) :
    Runs sys (Act.readAt m (site m) (key "constructor")) s (.ok (.object (Module.errorId m k))) s := by
  obtain ⟨n,eq⟩ := depth m k
  have path := lookup m k n
  rw [← eq,← same] at path
  exact Runs.readFound (by rw [same]; exact uncallable m k)
    (by rw [same]; exact clear m k) path .done

def family : Tag → ErrorKind
  | .typeError => .typeError
  | .referenceError => .reference

def localId (m : Module) (k : Tag) := Module.errorId m (family k)

theorem distinct {a b : Tag} (eq : localId m a = localId m b) : a = b := by
  have off : (family a).offset = (family b).offset :=
    Nat.add_left_cancel (Nat.add_left_cancel eq)
  cases a <;> cases b <;> first | rfl | cases off

theorem catch_iff {sys : Machine} {s : World} {a : Tag} {b : Fault}
    (same : s.heap = implicitAt m (family a)) :
    Catch ⟨.caller,a⟩ b ↔ b.site = .caller ∧
      Runs sys (Act.readAt m (site m) (key "constructor")) s (.ok (.object (localId m b.kind))) s := by
  rw [Objects.ErrorRealm.caught_iff]
  constructor
  · intro eq; cases eq; exact ⟨rfl,reads same⟩
  · obtain ⟨origin,kind⟩ := b
    rintro ⟨eq,run⟩
    change origin = .caller at eq
    have ids := ((reads same).deterministic run).1
    have exactKind : a = kind := distinct (m := m) (Objects.Value.object.inj (Except.ok.inj ids))
    cases eq; cases exactKind; rfl

end JsProof.Flow.Errors
