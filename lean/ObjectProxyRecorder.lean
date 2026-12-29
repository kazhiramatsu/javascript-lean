import ObjectProxyKeyList
import ObjectProxyAssign
import ObjectEnumerateOrdinary

/-! Effectful handler and list getters. A successful accessor can
return a fresh rest arrow. It closes over the actual getter receiver.
Every arrow invocation records a distinct copy of its arguments.
Only immutable event projections are observable. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Proxies.Recorder
open Values

structure Entry where
  name : Text
  receiver : Value
  args : Option (List Value)
  deriving Repr

inductive Trap where
  | keys (list : ObjectId)
  | own (table : List (Key × Descriptor))
  deriving Repr

structure Closure where
  label : Text
  receiver : Value
  trap : Trap
  deriving Repr

inductive Getter where
  | constant (label : Text) (v : Value)
  | arrow (label entry : Text) (trap : Trap)
  deriving Repr

structure State where
  getters : List (ObjectId × Getter)
  closures : List (ObjectId × Closure) := []
  events : List Entry := []
  deriving Repr

abbrev Store := Heap State

def record (h : Store) (e : Entry) : Store :=
  {h with extra := {h.extra with events := e :: h.extra.events}}

def close (h : Store) (a : Closure) : Store :=
  let (id,t) := h.allocate {}
  {t with extra := {t.extra with closures := (id,a) :: t.extra.closures}}

def call : Calls State := fun fn receiver args h =>
  if !args.isEmpty then (.typeError,h)
  else match h.extra.getters.lookup fn with
    | some (.constant name v) => (.normal v,record h ⟨name,receiver,none⟩)
    | some (.arrow name label trap) =>
      let t := record h ⟨name,receiver,none⟩
      (.normal (.object t.nodes.length),close t ⟨label,receiver,trap⟩)
    | none => (.typeError,h)

def enter (h : Store) (fn : ObjectId) (args : List Value) : Option (Trap × Store) := do
  let a ← h.extra.closures.lookup fn
  return (a.trap,record h ⟨a.label,a.receiver,some args⟩)

theorem closed (h : Store) (a : Closure) (args : List Value) :
    enter (close h a) h.nodes.length args =
      some (a.trap,record (close h a) ⟨a.label,a.receiver,some args⟩) := by
  simp only [enter,close,Heap.allocate,List.lookup]
  rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
  rfl

theorem captured {h : Store} {fn getter label trap}
    (found : h.extra.getters.lookup fn = some (.arrow getter label trap))
    (receiver : Value) (args : List Value) :
    ∃ t u, call fn receiver [] h = (.normal (.object h.nodes.length),t) ∧
      enter t h.nodes.length args = some (trap,u) ∧
      u.extra.events = ⟨label,receiver,some args⟩ :: ⟨getter,receiver,none⟩ :: h.extra.events := by
  let t := record h ⟨getter,receiver,none⟩
  let f : Closure := ⟨label,receiver,trap⟩
  refine ⟨close t f, _, ?_, closed t f args, rfl⟩
  unfold call
  rw [found]
  rfl

def lookup (h : Store) (i : ObjectId) (k : Key) : Outcome State (Option ObjectId) :=
  match Objects.get call h i k (.object i) h.nodes.length with
  | some (.normal (.object fn),t) => (.normal (some fn),t)
  | some (_,t) => (.typeError,t)
  | none => (.typeError,h)

def keys (limit : Nat) (h : Store) (fn _handler target : ObjectId) : Outcome State (List Key) :=
  match enter h fn [.object target] with
  | some (.keys list,s) =>
    (KeyList.read (KeyList.numeric call) limit s list).getD (.typeError,s)
  | _ => (.typeError,h)

def own (h : Store) (fn _handler target : ObjectId) (k : Key) : Outcome State Report :=
  match enter h fn [.object target,Enumerate.nameValue k] with
  | some (.own table,t) =>
    match table.lookup k with
    | some d => (.normal (.full d),t)
    | none => (.typeError,t)
  | _ => (.typeError,h)

theorem reported {h t : Store} {fn handler target k r}
    (ok : own h fn handler target k = (.normal r,t)) :
    ∃ table d, enter h fn [.object target,Enumerate.nameValue k] = some (.own table,t) ∧
      table.lookup k = some d ∧ r = .full d := by
  unfold own at ok
  split at ok
  · rename_i table u ran
    cases found : table.lookup k with
    | none => rw [found] at ok; cases ok
    | some d => rw [found] at ok; cases ok; exact ⟨table,d,ran,found,rfl⟩
  · cases ok

theorem acquired {h t : Store} {limit fn handler target names}
    (ok : keys limit h fn handler target = (.normal names,t)) :
    ∃ list s, enter h fn [.object target] = some (.keys list,s) ∧
      KeyList.Obtained (KeyList.numeric call) limit s list names t := by
  unfold keys at ok
  split at ok
  · rename_i list u ran
    refine ⟨list,u,ran,KeyList.read_iff.mp ?_⟩
    cases read : KeyList.read (KeyList.numeric call) limit u list with
    | none => rw [read] at ok; cases ok
    | some r => rw [read] at ok; exact congrArg some ok
  · cases ok

end JsProof.Objects.Proxies.Recorder
