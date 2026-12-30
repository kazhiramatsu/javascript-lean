import ObjectIntlSubclassKinds
import ObjectIntlSubclassSetup
import ObjectIntlCanonicalTag
import ObjectIntlEmptyOptionsFresh

/-!
Construct the ordinary receiver when requested, then execute super
with the derived newTarget. The own marker is a subsequent Set, so an
inherited setter would be observable. The service name and tags are
projected through an explicit brand map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Values (Text)
open Options (field ascii)
open Temporal.Target (plain parent Instance instance_of)
open ConstructorRealm (instanceObject)

def putTag := field "isCustom"
def yes := Value.primitive (.flag true)
def marked := (instanceObject 6).put putTag (.fresh yes)
def de := Value.primitive (.text (ascii "de"))
def custom (only : Bool) : ObjectId := if only then 8 else 9
def seed (only : Bool) (name : String) := if only then start name else created (start name) 2
def opened (only : Bool) (name : String) := created (seed only name) 6
def finish (only : Bool) (name : String) := (opened only name).setNode (custom only) marked
def brands (kind : Kind) (only : Bool) : Slots :=
  let first := register (fun _ _ => false) 8 kind.service
  register first (custom only) kind.service

def Real (kind : Kind) (only : Bool) := (only = true ↔ kind = .locale)


theorem unavailable (k : Kind) (call : Calls Unit) :
    let h := created (start k.property) 2
    Get call h 8 putTag (.object 8) 3 (.normal .undef,h) := by
  have miss : (proto k.property false).own putTag = none := by cases k <;> rfl
  exact ⟨none,.parent (o:=instanceObject 2) rfl rfl rfl
    (.parent (o:=proto k.property false) rfl miss rfl (.missing (o:={}) rfl rfl rfl)),.absent⟩

theorem assigned (k : Kind) (only : Bool) (call : Calls Unit) :
    Set call (opened only k.property) (custom only) putTag yes (.object (custom only)) 4
      (.normal true,finish only k.property) := by
  have n : (opened only k.property).node (custom only) = some (instanceObject 6) := by cases only <;> rfl
  have p : (opened only k.property).node 6 = some (Temporal.Target.prototypeObject 2 7) := by
    cases only <;> rfl
  have b : (opened only k.property).node 2 = some (proto k.property false) := by cases only <;> rfl
  have r : (opened only k.property).node 0 = some {} := by cases only <;> rfl
  have miss : (proto k.property false).own putTag = none := by cases k <;> rfl
  exact ⟨none,.parent n rfl rfl (.parent p rfl rfl (.parent b miss rfl (.missing r rfl rfl))),
    .absent (.create n rfl rfl)⟩

structure Constructed (k : Kind) (only : Bool) : Prop where
  classDefinition : Heritage k.property false
  accepted : Canonical.Admitted (ascii "de") (ascii "de")
  arguments : k.service ≠ .display
  empty : EmptyOptions.Clean k.service (seed only k.property)
  ordinary : only = false → Uses k.service (start k.property) 3 2 [de] ∧
    ∀ call, Get call (seed only k.property) 8 putTag (.object 8) 3 (.normal .undef,seed only k.property)
  superTarget : parent (seed only k.property) 7 = some (.normal (some 3),seed only k.property)
  customBirth : ∀ (A : Type) (next : Allocate.Initializer Unit A),
    classBody (some 7) [de] (seed only k.property)
      (fun t xs h => Allocate.begin k.service 3 (some t) (xs ++ [.undef]) h
        (Allocate.ordinary ops) ops fallback next) =
      next (custom only) [de,.undef] (opened only k.property)
  write : ∀ call, Set call (opened only k.property) (custom only) putTag yes (.object (custom only))
    4 (.normal true,finish only k.property)
  after : ∀ call, Get call (finish only k.property) (custom only) putTag (.object (custom only)) 1
    (.normal yes,finish only k.property)
  origin : ∀ r, Lineage.objectGet r (finish only k.property) (.object (custom only)) =
    some (.normal (.object 6),finish only k.property)
  stored : brands k only (custom only) k.service.name = true
  unchanged : only = false → brands k only 8 k.service.name = true

theorem constructed (k : Kind) (only : Bool) : Constructed k only := by
  have outside : k.service ≠ .display := by cases k <;> intro e <;> cases e
  refine ⟨formedClass _ _,Canonical.accepted rfl,outside,EmptyOptions.clean outside _,?_,?_,?_,
    assigned _ _,?_,?_,initialized_here _ _ _,?_⟩
  · intro none;cases none; exact ⟨directs _ _ _,unavailable k⟩
  · cases only <;> rfl
  · intro A next
    have choose := derived k.service k.property [de,.undef]
    cases only
    · exact choose.2 A next
    · exact choose.1 A next
  · intro call
    have eq : (finish only k.property).node (custom only) = some marked := by cases only <;> rfl
    exact ⟨_,.own eq (Object.own_put _ _ _),.data⟩
  · intro r; cases only <;> rfl
  · intro no
    cases no
    change register (fun _ _ => false) 8 k.service 8 k.service.name = true
    exact initialized_here (fun _ _ => false) 8 k.service

end JsProof.Objects.Intl.Subclass
