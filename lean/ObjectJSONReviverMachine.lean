import ObjectJSONReviverRules

/-! Exact correspondence of the executable operations and the
relational trace. A recursion bound is a depth bound. Siblings get
the same available depth, with the heap threaded left to right. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

variable {S : Type}

def Implements (invoke : Invocation S) (visit : Visit S) :=
  ∀ ed h i k, Models (invoke ed h i k) (visit ed h i k)

theorem children_model {invoke : Invocation S} {visit : Visit S}
    (ops : Ops S) (child : Implements invoke visit) (info : Text → Edition)
    (i : ObjectId) (xs : List Text) (h : Heap S) :
    Models (children ops invoke info i xs h) (Each ops visit info i xs h) := by
  induction xs generalizing h with
  | nil =>
    intro out
    exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | cons k ks ih =>
    rw [children,Each]
    apply compose (child _ _ _ _)
    intro v t
    apply compose (update_model _ _ _ _ _)
    exact fun _ u => ih u

theorem descend_model {invoke : Invocation S} {visit : Visit S}
    (ops : Ops S) (child : Implements invoke visit) (ed : Edition) (v : Value) (h : Heap S) :
    Models (descend ops invoke ed v h) (Descend ops visit ed v h) := by
  cases v with
  | primitive | symbol =>
    intro out
    exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | object i =>
    rw [descend,Descend]
    apply compose (names_model _ _ _)
    exact children_model ops child _ _

theorem machine (ops : Ops S) (fuel : Nat) : Implements (run ops fuel) (Trace ops fuel) := by
  induction fuel with
  | zero =>
    intro ed h i k out
    exact ⟨(fun eq => by cases eq),False.elim⟩
  | succ n ih =>
    intro ed h i k
    rw [run,Trace]
    apply compose (fact _)
    intro v t
    apply compose (descend_model ops ih _ _ _)
    exact fun _ _ => fact _

theorem run_iff {ops : Ops S} {n e h i k out} :
    run ops n e h i k = some out ↔ Trace ops n e h i k out :=
  machine _ _ _ _ _ _ _

def Starts (ops : Ops S) (fuel : Nat) (edition : Edition) (proto : ObjectId)
    (h : Heap S) (v : Value) : Rule S Value :=
  let (id,t) := h.allocate (root proto v)
  Trace ops fuel edition t id []

theorem start_iff {ops : Ops S} {n e proto h v out} :
    start ops n e proto h v = some out ↔ Starts ops n e proto h v out := run_iff

theorem ignores_status {ops : Ops S} {visit : Visit S} {info i key ks s v t accepted u out}
    (called : visit (info key) s i key (.normal v,t))
    (status : Update ops i key v t (.normal accepted,u))
    (tail : Each ops visit info i ks u out) :
    Each ops visit info i (key::ks) s out :=
  Through.normal called (Through.normal status tail)

theorem update_throws {ops : Ops S} {visit : Visit S} {info i key ks s v t error u}
    (called : visit (info key) s i key (.normal v,t))
    (status : Update ops i key v t (.throwValue error,u)) :
    Each ops visit info i (key::ks) s (.throwValue error,u) :=
  Through.normal called (Through.throw status)

theorem get_throws {ops : Ops S} {s i k e t} (fuel : Nat) (ed : Edition)
    (abrupt : ops.get s i k = some (.throwValue e,t)) :
    Trace ops (fuel+1) ed s i k (.throwValue e,t) :=
  Through.throw abrupt

end JsProof.Objects.Reviver
