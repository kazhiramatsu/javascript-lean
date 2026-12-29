import Test262ModuleMirrorSurface

/-!
Accept only a linked, closed constant-export module. The load and
instantiation are shared by both profiles. Tag checks leave the module
cold. Enumerating and then inspecting exports executes the live code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleMirror
open ModuleLive
open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)

def script (mode : Mode) : List File → Option Script
  | [r,d] => do
    return ⟨r.name,← parse (Read.entry mode) r,← Parse.one d⟩
  | _ => none

inductive Script.Reads (mode : Mode) : List File → Script → Prop where
  | pair : Parsed (Read.entry mode) r e → Parse.one d = some u →
      Reads mode [r,d] ⟨r.name,e,u⟩

theorem scriptRead {mode files p} (ok : script mode files = some p) :
    Script.Reads mode files p := by
  unfold script at ok
  split at ok
  · obtain ⟨_,root,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,body,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .pair (parsed root) body
  · contradiction

def Script.inspect (p : Script) (s : Env) (xs : List String) : Bool :=
  match p.entry.probe with
  | .tag d => decide (deferredTag = d)
  | .exotic q => q.check p s xs
  | _ => false

def validate (mode : Mode) (files : List File) : Bool := Id.run do
  let some p := script mode files | return false
  let some s := instantiate p.db [p.dependency] | return false
  let some xs := ModuleNamespace.names p.db p.dependency.name | return false
  return decide p.shape && p.dependency.code.all closed &&
    decide (Modules.link p.db p.name = some .ready) && p.inspect s xs

inductive Observed (p : Script) (s : Env) (xs : List String) : Probe → Prop where
  | tag : tagTests (p.namespaceObject xs) ⟨s,none⟩ = (.ok (expectedTag d),⟨s,none⟩) →
      d.enumerable = false → Observed p s xs (.tag d)
  | surface : Inspected q p s xs t → Observed p s xs (.exotic q)

theorem observed {p : Script} {s xs} (ok : p.inspect s xs = true) :
    Observed p s xs p.entry.probe := by
  unfold Script.inspect at ok
  cases q : p.entry.probe with
  | tag d =>
    rw [q] at ok
    have h := stable (of_decide_eq_true ok) (p.namespaceObject xs) ⟨s,none⟩
    exact .tag h.1 h.2
  | exotic desc =>
    rw [q] at ok
    obtain ⟨_,e⟩ := Shape.sound ok
    exact .surface e
  | json => rw [q] at ok; contradiction

structure ScriptPass (mode : Mode) (files : List File) (p : Script) (s : Env) (xs : List String) : Prop where
  read : Script.Reads mode files p
  target : p.shape
  consts : p.dependency.code.all closed = true
  linked : Modules.Links p.db p.name .ready
  instantiated : instantiate p.db [p.dependency] = some s
  exports : ModuleNamespace.names p.db p.dependency.name = some xs
  observations : Observed p s xs p.entry.probe

theorem validated {mode files} (ok : validate mode files = true) :
    ∃ p s xs, ScriptPass mode files p s xs := by
  unfold validate at ok
  simp only [Id.run,pure] at ok
  split at ok
  next p read =>
    split at ok
    next s initial =>
      split at ok
      next xs found =>
        simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨target,decls⟩,link⟩,observations⟩ := ok
        exact ⟨p,s,xs,scriptRead read,target,decls,Modules.link_sound link,
          initial,found,observed observations⟩
      · contradiction
    · contradiction
  · contradiction

end JsProof.Test262.ModuleMirror
