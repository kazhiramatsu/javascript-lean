import Test262ModuleDeferredRead
import Test262ModuleDeferredLaws
import Test262ModuleSourceExport

/-!
Load the whole graph before evaluation. Only eager requests execute
during initialization. The operational result of the root's operation
is checked against the source assertions and a separate trigger rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred
open Modules (File)

def Script.record (s : Script) : Modules.Record :=
  Modules.record [.request {name := s.setup} .effect,
    .request {name := s.dependency, deferred := true} (.namespaceObject "ns")]

def Program.database (p : Program) : Modules.Table :=
  let name := p.dependency.decl.name
  [(p.root,.valid p.input.record),
   (p.input.setup,.valid (Modules.record [.effect .pure])),
   (p.input.dependency,.valid (Modules.record [.effect .pure,.declaration name .pure,
     .publish name name]))]

def Program.loaded (p : Program) :=
  Modules.load p.database (Modules.loadBudget p.database) [] [p.root]

def Script.order (s : Script) := [s.dependency,s.setup]

def eager (r : Modules.Record) :=
  (r.requests.filter (fun q => !q.deferred)).map Modules.Request.name

theorem initialization (s : Script) : eager s.record = [s.setup] ∧
    Modules.requests s.record = [s.setup,s.dependency] := ⟨rfl,rfl⟩

def Program.expected (p : Program) := after p.dependency p.input.operation.triggers

def Program.run (p : Program) :=
  execute p.dependency.linked p.input.dependency p.input.operation initial

theorem Program.exact (p : Program) : p.run = (.ok (),p.expected) :=
  operation_rule p.dependency p.input.dependency p.input.operation []

def check (privateFeature : Bool) (files : List File) : Bool :=
  match Read.decode files with
  | none => false
  | some p =>
    ModuleSourceBinding.unique files &&
    decide (p.input.operation.requiresPrivate = privateFeature) &&
    decide (p.loaded = some (.ready (p.input.order ++ [p.root]))) &&
    decide (Modules.link p.database p.root = some .ready) &&
    p.input.initial.agrees initial.state &&
    p.input.final.agrees p.expected.state

structure Verified (feature : Bool) (files : List File) (p : Program) : Prop where
  read : Read.Reads files p
  names : ModuleSourceBinding.unique files = true
  metadata : p.input.operation.requiresPrivate = feature
  loaded : Modules.Loads p.database [] [p.root] (.ready (p.input.order ++ [p.root]))
  linked : Modules.Links p.database p.root .ready
  before : eager p.input.record = [p.input.setup]
  first : p.input.initial.agrees initial.state = true
  operation : p.run = (.ok (),p.expected)
  last : p.input.final.agrees p.expected.state = true

def Pass (feature : Bool) (files : List File) : Prop := ∃ p, Verified feature files p

theorem sound {feature files} (h : check feature files = true) : Pass feature files := by
  unfold check at h
  split at h
  · contradiction
  next p read =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨names,metadata⟩,loaded⟩,linked⟩,a⟩,b⟩ := h
    exact ⟨p,Read.decoded read,names,metadata,Modules.load_sound loaded,
      Modules.link_sound linked,(initialization p.input).1,a,p.exact,b⟩

theorem Verified.once {feature files p} (h : Verified feature files p)
    (forces : p.input.operation.triggers = true) :
    p.run = (.ok (),⟨[p.dependency.event],some (.ok ())⟩) ∧
    ∀ body, evaluate body p.run.2 = (.ok (),p.run.2) := by
  rw [h.operation,Program.expected,after,ite_eq_left forces]
  exact ⟨rfl,fun _ => rfl⟩

theorem Verified.unentered {feature files p} (h : Verified feature files p)
    (skips : p.input.operation.triggers = false) :
    p.run = (.ok (),initial) := by
  rw [h.operation,Program.expected,skips]
  rfl

end JsProof.Test262.ModuleDeferred
