import Test262ModuleComponentSyntax

/-!
Preserve request order in each source. The entry and the two dynamic
requests link against one table, sharing a single instance of the setup
module. Alias and path checks use the supplied graph rather than a list
of permitted filenames.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleComponent
open Modules (File Item)
open ModuleCoordination (need delayed provide)

namespace Read
open ModuleSourceBinding.Read (parse Parsed parsed)

def decode : List File → Option Program
  | [m,a,b,c,d,u,h,s] => do
    let r ← parse root m
    let x ← parse starter a
    let y ← parse append b
    let z ← parse join c
    let l ← parse append d
    let f ← parse middle u
    let g ← parse release h
    let _ ← parse shared s
    return ⟨⟨m.name,r⟩,⟨a.name,x⟩,⟨b.name,y⟩,⟨c.name,z⟩,⟨d.name,l⟩,
      ⟨u.name,f⟩,⟨h.name,g⟩,s.name⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | graph : Parsed root m r → Parsed starter a x → Parsed append b y →
      Parsed join c z → Parsed append d l → Parsed middle u f → Parsed release h g →
      Parsed shared s () → Reads [m,a,b,c,d,u,h,s]
        ⟨⟨m.name,r⟩,⟨a.name,x⟩,⟨b.name,y⟩,⟨c.name,z⟩,⟨d.name,l⟩,⟨u.name,f⟩,⟨h.name,g⟩,s.name⟩

theorem decoded {files p} (h : decode files = some p) : Reads files p := by
  unfold decode at h
  split at h
  · obtain ⟨_,m,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,a,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,b,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,c,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,d,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,u,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,g,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨⟩,s,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed m) (parsed a) (parsed b) (parsed c) (parsed d)
      (parsed u) (parsed g) (parsed s)
  · contradiction
end Read

def eager (x : String) : Item := .request {name := x} .effect

def source (items : List Item) : Modules.Source := .valid (Modules.record items)

def Program.db (p : Program) : Modules.Table :=
  [(p.root.name,source (need p.root.code.shared ["aStarted"])),
   (p.starter.name,source (need p.starter.code.shared ["blocker","aStarted"] ++
      [eager p.starter.code.dep])),
   (p.member.name,source [eager p.member.code.dep]),
   (p.join.name,source [eager p.join.code.left,eager p.join.code.right]),
   (p.leaf.name,source [eager p.leaf.code.dep]),
   (p.middle.name,source [delayed p.middle.code.dep p.middle.code.name]),
   (p.release.name,source (need p.release.code.dep ["blocker"])),
   (p.shared,source (provide "blocker" ++ provide "aStarted"))]

def Program.shape (p : Program) : Prop :=
  p.root.code.shared = p.shared ∧ p.starter.code.shared = p.shared ∧
    p.release.code.dep = p.shared ∧ p.root.code.first = p.starter.name ∧
    p.starter.code.dep = p.member.name ∧ p.member.code.dep = p.starter.name ∧
    p.root.code.second = p.join.name ∧ p.join.code.left = p.middle.name ∧
    p.join.code.right = p.release.name ∧ p.middle.code.dep = p.leaf.name ∧
    p.leaf.code.dep = p.member.name ∧ p.member.name ≠ p.starter.name

instance (p : Program) : Decidable p.shape := by unfold Program.shape; infer_instance

theorem backEdge {p : Program} (g : p.shape) :
    p.starter.code.dep = p.member.name ∧ p.member.code.dep = p.starter.name ∧
    p.member.name ≠ p.starter.name := by
  obtain ⟨_,_,_,_,a,b,_,_,_,_,_,c⟩ := g
  exact ⟨a,b,c⟩

end JsProof.Test262.ModuleComponent
