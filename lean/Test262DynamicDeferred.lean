import Test262DynamicSourceObject
import Test262ModuleDeferred
import Test262ModuleDynamicLoad

/-!
A dynamic deferred call with a JavaScript dependency that has no
statements or requests. Resolution and linking still have to succeed.
The promise resolver reads "then" from the deferred namespace. It must
not invoke synchronous evaluation to perform that read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicDeferred
open Modules (File)
open DynamicActive (Batch Tasks Enters)
open ModuleDeferred (Cell Body Linked)

abbrev Program := DynamicLiteral.Program .deferred
abbrev decode := DynamicLiteral.decode .deferred
abbrev resolved := DynamicSourceObject.resolved

def table (dep : File) : Modules.Table := [(dep.name,.valid {})]

def target (root dep : File) (p : Program) :=
  decide (Modules.Parse.ascii p.specifier = some dep.name) &&
  DynamicSource.emptyModule root.name dep.name dep &&
  decide (Modules.table [dep] = some (table dep)) &&
  decide (Modules.link (table dep) dep.name = some .ready)

structure Target (root dep : File) (p : Program) : Prop where
  name : Modules.Parse.ascii p.specifier = some dep.name
  file : DynamicSource.JavaScript root.name dep.name dep
  supplied : Modules.table [dep] = some (table dep)
  linked : Modules.Links (table dep) dep.name .ready

theorem available {root dep p} (h : target root dep p = true) : Target root dep p := by
  simp only [target,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨name,file⟩,supplied⟩,linked⟩ := h
  exact ⟨name,DynamicSource.loaded file,supplied,Modules.link_sound linked⟩

def namespaceFor (body : Body σ) : Linked σ :=
  ⟨body,[],fun _ _ => .error .reference⟩

def deliver (body : Body σ) (state : Cell σ) (id : Nat) (dep : File)
    (batch : Batch) : Option (Tasks × Cell σ) := do
  let [r] := batch.requests | none
  guard (r.attributes.isEmpty && decide (Modules.Parse.ascii r.name = some dep.name))
  let (.ok (.scalar .undef),afterRead) := ModuleDeferred.get (namespaceFor body) (.name "then") state | none
  return (← batch.tasks.settle r.id (.fulfilled (.object id)),afterRead)

theorem delivers {p : Program} {root dep} (ok : Target root dep p) (strict : Bool)
    (body : Body σ) (state : Cell σ) (id : Nat) :
    deliver body state id dep (p.snapshot strict).batch = some (resolved id,state) := by
  unfold deliver
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (true && decide (Modules.Parse.ascii p.specifier = some dep.name)) = _
    rw [decide_eq_true ok.name]; rfl
  rfl

def check (strict : Bool) : List File → Bool
  | [root,dep] =>
    match decode root.source with
    | none => false
    | some p => p.allowed strict && target root dep p
  | _ => false

structure Obtained (strict : Bool) (root dep : File) (p : Program) : Prop where
  parsed : DynamicLiteral.Reads .deferred strict root.source p
  reached : Enters strict p.form
  ran : p.script strict = some (p.snapshot strict)
  issued : (p.snapshot strict).declarations.entered = [.deferred p.specifier]
  loaded : Target root dep p
  request : (p.snapshot strict).batch.requests = [⟨0,.literal p.specifier,p.specifier,[]⟩]
  pending : (p.snapshot strict).batch.tasks.lookup 0 = some (.pending [])
  assertions : ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected
  completion : (p.snapshot strict).result = p.form.completion 0
  response : ∀ (σ : Type) (body : Body σ) (s : Cell σ) (id : Nat),
    deliver body s id dep (p.snapshot strict).batch = some (resolved id,s)
  fulfilled : ∀ id, (resolved id).fresh = 1 ∧
    (resolved id).lookup 0 = some (.settled (.fulfilled (.object id))) ∧
    (resolved id).queue = [] ∧ (resolved id).unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p, files = [root,dep] ∧ Obtained strict root dep p

theorem accepted {root dep : File} {p : Program} {strict}
    (read : decode root.source = some p)
    (h : p.allowed strict = true) (valid : target root dep p = true) :
    Obtained strict root dep p := by
  have done := DynamicLiteral.step p strict h
  have supplied := available valid
  simp only [DynamicLiteral.Program.allowed,Bool.and_eq_true_iff] at h
  obtain ⟨⟨entered,correct⟩,_⟩ := h
  exact ⟨DynamicLiteral.decoded strict read,(DynamicActive.enabled_iff _ _).mp entered,done,rfl,
    supplied,rfl,rfl,DynamicActive.with_pass _ correct,rfl,
    fun _ body s id => delivers supplied strict body s id,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem sound {strict files} (h : check strict files = true) : Pass strict files := by
  unfold check at h
  split at h
  next root dep =>
    split at h
    next => contradiction
    next p read =>
      obtain ⟨allowed,valid⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨root,dep,p,rfl,accepted read allowed valid⟩
  next => contradiction

theorem both {files} (h : check true files = true) : ∀ strict, Pass strict files := by
  intro strict
  unfold check at h
  split at h
  next root dep =>
    split at h
    next => contradiction
    next p read =>
      obtain ⟨allowed,valid⟩ := Bool.and_eq_true_iff.mp h
      simp only [DynamicLiteral.Program.allowed,Bool.and_eq_true_iff] at allowed
      refine ⟨root,dep,p,rfl,accepted read ?_ valid⟩
      simp only [DynamicLiteral.Program.allowed,Bool.and_eq_true_iff]
      exact ⟨⟨DynamicActive.sloppy_allowed allowed.1.1 strict,allowed.1.2⟩,allowed.2⟩
  next => contradiction

end JsProof.Test262.DynamicDeferred
