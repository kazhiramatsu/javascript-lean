import Test262ModuleFailureGraph
import Test262ModuleFailureJobs
import Test262ModuleNamespaceKeys

/-!
A literal throws a fresh heap object. Getting the same export again
does not run the body, even if the caller allocated or mutated objects
between the two requests. Reading a symbol or "then" skips evaluation
even in the presence of a previously saved throw completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleFailure
open Objects
open ModuleDeferred (Cell Body evaluate mapped)

abbrev Store := Heap Unit
abbrev Cache := Cell Store ObjectId

def Literal.key (v : Literal) : Key := .string (ModuleNamespace.units v.field)
def Literal.payload (v : Literal) : Objects.Value := .primitive (.text v.message)
def Literal.record (v : Literal) : Object :=
  ({prototype := some 0} : Object).put v.key (.fresh v.payload)

def raise (v : Literal) : Body Store ObjectId := fun s =>
  let (id,t) := s.allocate v.record
  (.error id,t)

def demand (k : ModuleNamespace.Key) (f : Body Store ObjectId) (s : Cache) : Except ObjectId Unit × Cache :=
  match mapped k with
  | none => (.ok (),s)
  | some _ => evaluate f s

def first (o : Origin) (f : Body Store ObjectId) (s : Cache) :=
  match o with
  | .twice _ k => demand (.name k) f s
  | _ => evaluate f s

theorem first_step {p : Program} (h : Linked p) (f s) :
    first p.entry.origin f s = evaluate f s := by
  cases e : p.entry.origin with
  | twice x k =>
    have r := h.identity
    unfold Program.route at r
    rw [e] at r
    cases b : p.bridge with
    | none =>
      rw [b] at r
      have m : mapped (.name k) = some k := r.2
      simp only [first,demand,m]
    | some pair => rw [b] at r; cases r
  | early | late => rfl

theorem ordinary (f : Body Store ObjectId) (s : Cache) :
    demand .tag f s = (.ok (),s) ∧ demand (.name "then") f s = (.ok (),s) := ⟨rfl,rfl⟩

/-- The next demand can use a different export and a different heap.
    Its result has the exact id of the original throw. -/
theorem rethrow {k : String} (name : demands k) {f : Body Store ObjectId} {s t id}
    (h : evaluate f s = (.error id,t)) (u : Store) (other : Body Store ObjectId) :
    demand (.name k) other {t with state := u} = (.error id,{t with state := u}) := by
  have saved := (ModuleDeferred.memoized h).1
  unfold demands at name
  simp only [demand,name,evaluate,saved]

def idOf (v : Literal) (s : Store) := (s.allocate v.record).1
def saved (v : Literal) (s : Store) : Cache :=
  ⟨(s.allocate v.record).2,some (.error (idOf v s))⟩

structure Thrown (p : Program) (s : Store) (id : ObjectId) (t : Cache) : Prop where
  enters : first p.entry.origin (raise p.thrown) ⟨s,none⟩ = (.error id,t)
  fresh : s.node id = none
  object : t.state.node id = some p.thrown.record
  property : p.thrown.record.own p.thrown.key = some (.fresh p.thrown.payload)
  cached : t.cached = some (.error id)
  propagates : ∀ other u, demand (.name p.entry.key) other {t with state := u} =
      (.error id,{t with state := u})

theorem Linked.allocation {p : Program} (h : Linked p) (s : Store) :
    Thrown p s (idOf p.thrown s) (saved p.thrown s) := by
  have run : evaluate (raise p.thrown) ⟨s,none⟩ =
      (.error (idOf p.thrown s),saved p.thrown s) := rfl
  exact ⟨(first_step h _ _).trans run,s.allocate_fresh _,s.node_allocate _,
    Object.own_put _ _ _,(ModuleDeferred.memoized run).1,
    fun other u => rethrow h.trigger run u other⟩

theorem Thrown.again {p s id t} (h : Thrown p s id t) :
    demand (.name p.entry.key) (raise p.thrown) t = (.error id,t) :=
  h.propagates _ t.state

end JsProof.Test262.ModuleFailure
