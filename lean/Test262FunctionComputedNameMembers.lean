import Test262FunctionComputedNameSyntax

/-! Each source entry is installed with its computed property key, preserving the evaluated order. Class expressions use the existing constructor path, including explicit names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (Hosts State)

def install (hosts : Hosts) : List Entry → State → Option State
  | [],s => some s
  | e::es,s => do
    guard e.label.accept
    let t ← e.member.install hosts s
    install hosts es t

inductive Entries (hosts : Hosts) : List Entry → State → State → Prop where
  | nil : Entries hosts [] s s
  | cons {e : Entry} (key : e.label.Resolves e.label.units)
      (created : e.member.install hosts s = some u)
      (tail : Entries hosts es u t) : Entries hosts (e::es) s t

theorem installed {hosts es s t} (ok : install hosts es s = some t) :
    Entries hosts es s t := by
  induction es generalizing s with
  | nil => cases ok;exact .nil
  | cons e es ih =>
    obtain ⟨_,key,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,change,r⟩ := Assign.bind_some_iff.mp r
    exact .cons (resolved (guarded key)) change (ih r)

theorem Entries.metadata {hosts es s t} (steps : Entries hosts es s t) :
    FunctionMetadata.Installed hosts s (es.map Entry.member) t := by
  induction steps with
  | nil => exact .empty
  | cons _ step _ ih => exact .next step ih

theorem installation {e : Entry} {hosts : Hosts} {s t : State}
    (ok : e.member.install hosts s = some t)
    (simple : (e.form.code.kind == FunctionMetadata.Kind.classValue) = false) :
    FunctionMetadata.Installation s hosts false e.form.role e.label.units
      e.form.code hosts.base t :=
  FunctionMetadata.installed_member rfl simple ok

theorem decorated (label : Text) :
    ((Form.getter.code).slots label .getter).own infoName =
        some (FunctionSurface.info (.primitive (.text (ascii "get " ++ label)))) ∧
    ((Form.setter.code).slots label .setter).own infoName =
        some (FunctionSurface.info (.primitive (.text (ascii "set " ++ label)))) :=
  ⟨rfl,rfl⟩

theorem class_name (label : Text) :
    ((Form.classValue false).code.slots label .data).own infoName =
      some (FunctionSurface.info (.primitive (.text label))) ∧
    ((Form.classValue true).code.slots label .data).own infoName =
      some (FunctionSurface.info (FunctionSurface.str "C")) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.FunctionComputedName
