import Test262IntlRangeErrorsRealm
import ObjectIntlCanonicalDense
import ObjectIntlResolveOrder
import ObjectIntlOptionRange

/-!
Construction before a range method. The US request uses a primitive
tag and the Brazilian request a dense singleton array. ResolveOptions
canonicalizes both lists and prepares absent options. No selected locale
or pattern occurs in the range preconditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Objects.Intl
open IntlConstruction (ctor proto calls)
open Options (ascii)
open Scene (V Store)

inductive Setup where
  | number | plural | us | date | missing | now | parts
  deriving Repr, DecidableEq, Lean.ToExpr

def Setup.service : Setup → Service
  | .number => .number
  | .plural | .us => .plural
  | .date | .missing | .now | .parts => .dateTime

def Setup.name : Setup → String
  | .number => "nf"
  | .plural | .us => "pr"
  | _ => "dtf"

def Setup.tags : Setup → Canonical.Tags
  | .us => [ascii "en-US"]
  | .now | .parts => [ascii "pt-BR"]
  | _ => []

def Setup.locales : Setup → V
  | .us => Locales.text (ascii "en-US")
  | .now | .parts => .object 22
  | _ => .undef

def Setup.args (s : Setup) := if s.tags.isEmpty then [] else [s.locales]
def Setup.scratch := ArrayCallback.Dense.buffer (some 0) [Locales.text (ascii "pt-BR")]
def Setup.frame (s : Setup) := Scene.initial s.service [scratch]
def Setup.made (s : Setup) := s.frame.allocate (ConstructorRealm.instanceObject proto)
def Setup.receiver (s : Setup) := s.made.1
def Setup.slots (s : Setup) := register (fun _ _ => false) s.receiver s.service

def Setup.canonical (s : Setup) :=
  if s = .us then
    (s.made.2.allocate (ArrayCallback.Dense.buffer (some 0) [Locales.text (ascii "en-US")])).2
  else s.made.2

def Setup.start (s : Setup) := (s.canonical.allocate {}).2
def Setup.indexOps := Canonical.plain calls Options.Range.ops 0 0

namespace Setup
theorem selected (s : Setup) : IntlConstruction.Selected s.service s.frame := by
  apply IntlConstruction.selected
  cases s <;> kernel_rfl

theorem allocated (s : Setup) :
    instanceAt (IntlConstruction.ops s.frame) (fun _ => proto) ctor s.frame =
      some (.normal s.receiver,s.made.2) := by
  let ops := IntlConstruction.ops s.frame
  have got : Get ops.calls s.frame ctor ConstructorRealm.protoKey (.object ctor)
      ops.fuel (.normal (.object proto),s.frame) := (selected s).prototype
  rw [instanceAt,ConstructorRealm.own_object got]
  rfl

theorem claims (s : Setup) :
    Canonical.collectInput indexOps s.made.2 s.locales = some (.normal s.tags,s.canonical) := by
  have usOK : Canonical.collect [] [ascii "en-US"] = some [ascii "en-US"] := by kernel_rfl
  have brOK : Canonical.collect [] [ascii "pt-BR"] = some [ascii "pt-BR"] := by kernel_rfl
  have array (f : Setup) : Canonical.collectInput indexOps f.made.2 (.object 22) =
      some (.normal [ascii "pt-BR"],f.made.2) :=
    Canonical.dense (raw:=[ascii "pt-BR"]) (proto:=some 0) calls Options.Range.ops
      (by rfl) (by decide) brOK
  cases s with
  | us => exact Canonical.one calls Options.Range.ops usOK
  | now => exact array .now
  | parts => exact array .parts
  | _ => rfl

def entered (s : Setup) : Prop :=
  ∀ A (next : Resolve.Continue Unit A),
    Allocate.begin s.service ctor (some ctor) s.args s.frame
      (Allocate.ordinary (IntlConstruction.ops s.frame)) (IntlConstruction.ops s.frame) (fun _ => proto)
      (fun i _ => Resolve.start s.service indexOps s.locales .undef next i) =
    next s.receiver s.tags .undef s.canonical

structure Prepared (s : Setup) : Prop where
  lookup : IntlConstruction.Selected s.service s.frame
  invoke : s.entered
  options : ∀ box, (Options.Site.mk s.service false).prepare box s.canonical .undef =
    some ⟨.normal s.canonical.nodes.length,s.start,[]⟩
  brand : s.slots s.receiver s.service.name = true
  stable : Scene.Stable s.start

theorem prepared (s : Setup) : Prepared s := by
  refine ⟨s.selected,?_,?_,initialized_here _ _ _,?_⟩
  · intro A next
    rw [Allocate.begin,invoked,Allocate.ordinary_agrees,s.allocated]
    change Resolve.start _ _ _ _ _ _ _ = _
    rw [Resolve.start,s.claims]
    cases s <;> rfl
  · intro box; cases s <;> rfl
  · apply Scene.Stable.pushed
    have first : Scene.Stable s.made.2 :=
      Scene.Stable.pushed (show Scene.Stable s.frame from ⟨_,_,rfl⟩) _
    rw [canonical]
    split
    · exact first.pushed _
    · exact first

end Setup
end JsProof.Test262.IntlRangeErrors
