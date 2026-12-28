import Test262WeakLifeRealm

/-!
Primitive validation takes place before GetPrototypeFromConstructor.
The primitive target gate, callable callback gate and missing NewTarget
all yield TypeError directly. Only fresh ordinary allocation installs
a WeakRef target or a cleanup callback and an empty list of cells.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def rejected := Action.pure .typeError

def output : Action → Option V
  | .pure (.normal v) => some v
  | .installRef i _ | .installRegistry i _ => some (.object i)
  | _ => none

theorem known_output {a v} (ok : output a = some v) (s : Weak.Memory) :
    (Weak.run s a).1 = .normal v := by
  cases a with
  | pure r =>
    cases r <;> cases ok
    rfl
  | installRef | installRegistry => cases ok;rfl
  | call => cases ok

def valid (s : State) (arg : V) : Brand → Bool
  | .ref => Keyed.eligible s.reg arg
  | .registry => callable s arg

def gate (s : State) (b : Brand) (withNew : Bool) (arg : V) :=
  withNew && valid s arg b

def install (id : ObjectId) (arg : V) : Brand → Option Action
  | .ref => some (.installRef id arg)
  | .registry => do
    let .object f := arg | none
    return .installRegistry id f

def allocate (s : State) (p : ObjectId) (b : Brand) (arg : V) :
    Option (Action × State) := do
  let (id,h) := s.heap.allocate (Boxing.blank p)
  let a ← install id arg b
  return (a,{s with heap := h})

def Allocated (s : State) (p : ObjectId) (b : Brand) (arg : V) (a : Action) (t : State) :=
  ∃ id, install id arg b = some a ∧ output a = some (.object id) ∧
    s.heap.node id = none ∧ t.heap.node id = some (Boxing.blank p) ∧
    t = {s with heap := (s.heap.allocate (Boxing.blank p)).2}

def init (s : State) (b : Brand) (withNew : Bool) (arg : V) :
    Option (Action × State) := do
  if gate s b withNew arg then
    readProto s b
    allocate s (proto b) b arg
  else return (rejected,s)

inductive Initialized (s : State) (b : Brand) (withNew : Bool) (arg : V) :
    Action → State → Prop where
  | rejected : (withNew = false ∨ valid s arg b = false) →
      Initialized s b withNew arg WeakLife.rejected s
  | created {a t} : withNew = true → valid s arg b = true → Proto s b →
      Allocated s (proto b) b arg a t → Initialized s b withNew arg a t

variable {s t : State} {a : Action} {b : Brand} {withNew : Bool} {arg : V} {id p : ObjectId}

theorem installed (ok : install id arg b = some a) : output a = some (.object id) := by
  cases b with
  | ref => cases ok;rfl
  | registry => cases arg <;> cases ok;rfl

theorem allocated (ok : allocate s p b arg = some (a,t)) : Allocated s p b arg a t := by
  obtain ⟨_,made,done⟩ := unpack ok
  cases done
  exact ⟨_,made,installed made,s.heap.allocate_fresh (Boxing.blank p),s.heap.node_allocate (Boxing.blank p),rfl⟩

theorem initialized (ok : init s b withNew arg = some (a,t)) :
    Initialized s b withNew arg a t := by
  unfold init at ok
  split at ok
  next yes =>
    obtain ⟨⟨⟩,read,more⟩ := unpack ok
    obtain ⟨ctor,gate⟩ := Bool.and_eq_true_iff.mp yes
    exact .created ctor gate (KeyedTable.verify_iff.mp read) (allocated more)
  next no =>
    cases ok
    apply Initialized.rejected
    cases withNew with
    | false => exact .inl rfl
    | true =>
      cases h : valid s arg b with
      | false => exact .inr rfl
      | true => exact False.elim (no (Bool.and_eq_true_iff.mpr ⟨rfl,h⟩))

theorem invalid_arg (no : valid s arg b = false) :
    init s b true arg = some (rejected,s) := by
  rw [init,gate,no];rfl

theorem no_new (s : State) (arg : V) (b : Brand) :
    init s b false arg = some (rejected,s) := rfl

theorem registry_born (ok : allocate s p .registry (.object id) = some (a,t))
    (σ : Weak.Memory) :
    ∃ i, (Weak.run σ a).1 = .normal (.object i) ∧
      (Weak.run σ a).2.lookup i = some (.registry id []) ∧
      (Weak.run σ a).2.kept = σ.kept := by
  obtain ⟨i,added,_⟩ := allocated ok
  cases added
  exact ⟨i,rfl,Weak.put_here _ _ _,rfl⟩
end JsProof.Test262.WeakLife
