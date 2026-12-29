import Test262ModuleMirrorReflect
import Test262ModuleSyncReady

/-!
A JavaScript namespace is created at link time with uninitialised
bindings. Only [[OwnPropertyKeys]] in this sequence demands the body.
The descriptor must come from the resulting live environment. The
absent-name check must also succeed there without running the body again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleMirror
open ModuleLive
open ModuleDeferred (Cell Linked)
open Modules (File)

structure Script where
  name : String
  entry : Entry
  dependency : UnitSource
  deriving Repr

def Script.db (p : Script) : Modules.Table :=
  [(p.name,.valid (Modules.record [.request p.entry.request (.namespaceObject "ns")])),
    (p.dependency.name,.valid (ModuleLive.record p.dependency.code))]

def Script.phase (p : Script) : ModuleSync.Inputs :=
  ⟨p.db,fun n => if n == p.name then .evaluating else .linked false⟩

def Script.shape (p : Script) : Prop :=
  p.entry.request = {name := p.dependency.name,deferred := true} ∧
  p.name ≠ p.dependency.name ∧ Modules.fileFormat p.name = some .javascript

instance (p : Script) : Decidable p.shape := by unfold Script.shape; infer_instance

def closed : Cmd → Bool
  | .declaration _ (.lexical true (.literal _)) | .publish .. | .empty => true
  | _ => false

def Script.body (p : Script) : ModuleDeferred.Body Env := fun s =>
  match ModuleLive.run p.db s [p.dependency] with
  | none => (.error .reference,s)
  | some after => (.ok (),after)

def Script.namespaceObject (p : Script) (keys : List String) : Linked Env where
  names := keys
  body := p.body
  binding s k :=
    match readExport p.db s p.dependency.name k with
    | some (.value v) => .ok v
    | some (.raised e) => .error e
    | none => .error .reference

def activated (s : Env) : Cell Env := ⟨s,some (.ok ())⟩

def inspect (m : Linked Env) (s : Env) (k : String) :
    Option (Option ModuleNamespace.Descriptor) :=
  match ModuleDeferred.own m (.name k) (activated s) with
  | (.ok d,_) => some d
  | _ => none

theorem inspected {m s k d} (h : inspect m s k = some d) :
    ModuleDeferred.own m (.name k) (activated s) = (.ok d,activated s) := by
  unfold inspect at h
  unfold ModuleDeferred.own at h ⊢
  cases key : ModuleDeferred.mapped (.name k) with
  | none => rw [key] at h; cases h; rfl
  | some x =>
    rw [key] at h
    simp only [ModuleDeferred.next,ModuleDeferred.exports,activated,ModuleDeferred.evaluate,
      ModuleDeferred.finish] at h ⊢
    split
    next present =>
      rw [ite_eq_left present] at h
      cases b : m.binding s x with
      | ok => rw [b] at h; cases h; simp only [b]
      | error => rw [b] at h; contradiction
    next absent =>
      rw [ite_eq_right absent] at h
      cases h
      rfl

def Shape.check (q : Shape) (p : Script) (s : Env) (xs : List String) : Bool := Id.run do
  let owner := p.dependency.name
  let some after := ModuleLive.run p.db s [p.dependency] | return false
  let m := p.namespaceObject xs
  return decide (q.reflects owner) && decide (ModuleSync.ready p.phase owner = some true) &&
    decide (q.keys = xs.map ModuleNamespace.Key.name ++ [.tag]) &&
    decide (inspect m after q.name = some (some q.expected)) &&
    decide (inspect m after q.absent = some none)

structure Inspected (q : Shape) (p : Script) (s : Env) (xs : List String) (after : Env) : Prop where
  reflection : q.reflects p.dependency.name
  ready : ModuleSync.Checks p.phase [] [p.dependency.name] true
  body : ModuleLive.Runs p.db s [p.dependency] after
  first : ModuleDeferred.keys (p.namespaceObject xs) ⟨s,none⟩ =
    (.ok q.keys,activated after)
  descriptor : ModuleDeferred.own (p.namespaceObject xs) (.name q.name) (activated after) =
    (.ok (some q.expected),activated after)
  absent : ModuleDeferred.own (p.namespaceObject xs) (.name q.absent) (activated after) =
    (.ok none,activated after)

theorem Shape.sound {q : Shape} {p s xs} (ok : q.check p s xs = true) :
    ∃ after, Inspected q p s xs after := by
  unfold Shape.check at ok
  simp only [Id.run,pure] at ok
  split at ok
  next after ran =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
    refine ⟨after,a,ModuleSync.searched b,ModuleLive.runs ran,?_,inspected d,inspected e⟩
    rw [c]
    apply ModuleDeferred.exported_list
    change p.body s = _
    rw [Script.body,ran]
  · contradiction

end JsProof.Test262.ModuleMirror
