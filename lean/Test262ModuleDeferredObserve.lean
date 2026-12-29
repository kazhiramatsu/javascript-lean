import Test262ModuleDeferredWalk
import Test262ModuleDeferredTrace

/-!
Read a namespace through the local binding, an explicit re-export or a
previously captured const. Collecting a dependency is distinct from
reading its namespace. In particular, an absent string key can demand
execution. The two symbol-like paths have no such effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Values

inductive Value where
  | scalar (v : Datum)
  | deferred (owner : String)
  deriving Repr, DecidableEq

def binding (x : String) : List Edge → Option String
  | [] => none
  | .deferred y name :: es => if x == name then some y else binding x es
  | _ :: es => binding x es

def exported (d : Dependency) (key : String) : Option Value := do
  match d.body with
  | .forward x _ =>
    if key == x then return .deferred (← binding x d.edges)
  | .publish x n _ =>
    if key == x then return .scalar n
  | _ => pure ()
  return .scalar .undef

def locate (p : Program) (w : World) (x : String) : List Edge → Option String
  | [] => none
  | .named owner key name :: es => do
    if x != name then return ← locate p w x es
    guard (w.finished.contains owner)
    let .deferred target ← exported (← p.find owner) key | none
    return target
  | .deferred target name :: es =>
    if x == name then some target else locate p w x es
  | .eager _ :: es => locate p w x es

structure Context where
  world : World
  captured : List (String × String) := []
  deriving Repr

def owner (p : Program) (s : Context) (x : String) : Option String :=
  (s.captured.lookup x).orElse fun _ => locate p s.world x p.root.edges

def read (p : Program) (s : Context) (x key : String) : Option (Context × Value) := do
  let m ← owner p s x
  match ModuleDeferred.mapped (.name key) with
  | none => return (s,.scalar .undef)
  | some k =>
    let w ← activate p s.world m
    let v ← exported (← p.find m) k
    return ({s with world := w},v)

theorem then_unchanged {p s x name} (h : owner p s x = some name) :
    read p s x "then" = some (s,.scalar .undef) := by
  unfold read
  rw [h]
  rfl

theorem demand {p s x key k t v} (mapped : ModuleDeferred.mapped (.name key) = some k)
    (ok : read p s x key = some (t,v)) :
    ∃ m, owner p s x = some m ∧ ModuleSync.Checks (inputs p s.world) [] [m] true ∧
      Executes p s.world [.visit m []] t.world ∧
      quiet t.world = true ∧ t.world.finished.contains m = true := by
  unfold read at ok
  rw [mapped] at ok
  obtain ⟨m,bound,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,demanded,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨m,bound,requested demanded,activated demanded⟩

def apply (p : Program) (s : Context) : Step → Option Context
  | .length n => do
    let xs ← s.world.events
    guard (xs.length == n)
    return s
  | .compare xs => do
    guard (equalLog (← s.world.events) xs)
    return s
  | .clear => some {s with world := {s.world with events := some []}}
  | .enter x k => do return (← read p s x k).1
  | .capture name x k => do
    let (u,.deferred m) ← read p s x k | none
    return {u with captured := (name,m)::u.captured}
  | .value x k v => do
    let (u,.scalar actual) ← read p s x k | none
    guard (Harness.same actual v)
    return u
  | .tag x v => do
    let _ ← owner p s x
    let some d := ModuleDeferred.ordinary .tag | none
    guard (decide (d.value = ModuleLive.V.scalar (.text v)))
    return s

def sequence (p : Program) (s : Context) : List Step → Option Context
  | [] => some s
  | a::as' => do sequence p (← apply p s a) as'

inductive Follows (p : Program) : Context → List Step → Context → Prop where
  | nil : Follows p s [] s
  | cons : apply p s a = some t → Follows p t rest u → Follows p s (a::rest) u

theorem follows {p s ss v} (h : sequence p s ss = some v) : Follows p s ss v := by
  induction ss generalizing s with
  | nil => cases h; exact .nil
  | cons a as' ih =>
    rw [sequence] at h
    obtain ⟨_,step,more⟩ := Objects.Assign.bind_some_iff.mp h
    exact .cons step (ih more)

theorem compared {p s t xs} (h : apply p s (.compare xs) = some t) :
    s.world.events = some xs ∧ t = s := by
  unfold apply at h
  cases e : s.world.events with
  | none => rw [e] at h; cases h
  | some ys =>
    rw [e] at h
    change (guard (equalLog ys xs = true) >>= fun _ => some s) = some t at h
    cases g : equalLog ys xs with
    | false => rw [g] at h; cases h
    | true =>
      rw [g] at h
      cases h
      rw [(equalLog_iff ys xs).mp g]
      exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleDeferredGraph
