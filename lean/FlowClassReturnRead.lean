import FlowClassReturnBase
import Test262ClassReturnObserve

/-! Read one property per path component. Observations cannot mutate the
    store or the activation, and an unsupported property has no transition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

variable {α β : Type} {x : α} {s t : State}

def Observes (plan : Task α) (fn : State → Option α) : Prop :=
  ∀ {s x t}, Runs machine plan s x t ↔ fn s = some x ∧ s = t

def inspect (fn : State → Option α) : Task α := fetch fn .done

theorem inspect_iff (fn : State → Option α) : Observes (inspect fn) fn := by
  intro s x t
  rw [inspect,fetch_iff]
  constructor
  · rintro ⟨_,ok,last⟩
    cases last
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,ok,.done⟩

theorem value_iff (v : α) : Observes (.done v) (fun _ => some v) := by
  intro s x t
  rw [Runs.done_iff,Option.some.injEq]

theorem Observes.bind {p : Task α} {f : State → Option α} {k : α → Task β}
    {g : State → α → Option β} (one : Observes p f)
    (next : ∀ a, Observes (k a) (fun s => g s a)) :
    Observes (p.bind k) (fun s => (f s).bind (g s)) := by
  intro s y t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨ok,rfl⟩ := one.mp first
    obtain ⟨got,rfl⟩ := (next _).mp rest
    exact ⟨by dsimp only; rw [ok]; exact got,rfl⟩
  · rintro ⟨run,rfl⟩
    obtain ⟨_,ok,got⟩ := splitBind run
    exact ⟨_,_,one.mpr ⟨ok,rfl⟩,(next _).mpr ⟨got,rfl⟩⟩

def property (id : ObjectId) (name : String) : Task JSVal :=
  match nameKey name with
  | none => .blocked "invalid property name"
  | some key =>
    fetch (fun s => Objects.search s.env.h id key s.env.h.nodes.length) fun
      | none => .done .undef
      | some ⟨_,.data v ..⟩ => .done v
      | some ⟨_,.accessor ..⟩ => .blocked "unexpected accessor"

theorem property_iff (id name) :
    Observes (property id name) (fun s => s.property id name) := by
  intro s value t
  dsimp only [property,State.property]
  cases nameKey name with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | some key =>
    dsimp only [Pure.pure,Bind.bind,Option.bind]
    rw [fetch,Runs.read_iff]
    cases Objects.search s.env.h id key s.env.h.nodes.length with
    | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
    | some hit =>
      rcases hit with _|⟨owner,d⟩
      · exact value_iff _
      cases d with
      | data => exact value_iff _
      | accessor => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def follow (v : JSVal) : List String → Task JSVal
  | [] => .done v
  | k::ks =>
    match v with
    | .object id => (property id k).bind fun next => follow next ks
    | _ => .blocked "path expects an object"

theorem follow_iff (v keys) : Observes (follow v keys) (fun s => s.follow v keys) := by
  induction keys generalizing v with
  | nil => exact value_iff _
  | cons k ks ih =>
    cases v with
    | object id =>
      exact Observes.bind (property_iff id k) (g := fun s y => s.follow y ks) ih
    | _ =>
      intro s x t
      exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def path (p : Derived.Path) : Task JSVal :=
  (inspect fun s => s.read p.root).bind fun v => follow v p.keys

theorem path_iff (p : Derived.Path) : Observes (path p) p.evaluate :=
  Observes.bind (inspect_iff fun s => s.read p.root)
    (g := fun s v => s.follow v p.keys) (fun v => follow_iff v p.keys)

end JsProof.Test262.Classes.ReturnFlow
