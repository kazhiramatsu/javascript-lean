import ObjectIntlResolvedArray

/-!
CanonicalizeLocaleList on a string first performs CreateArrayFromList
on a singleton. The algorithm uses own length and index 0, regardless
of inherited setters. CoerceOptionsToObject on undefined then allocates
a null-prototype options bag. These facts hold even with arbitrary
host callbacks. No result depends on the supported locale inventory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BareTag
open Values (Text)
open Canonical (Created normal output result)
open ResolvedRequest (Resolution Traversed)
open Options (ascii)
open Assign (lengthKey indexKey)
open Locales (text)
variable {S : Type}

/-- The standalone und subtag is the Unicode language identifier for an
undetermined language. No region or script participates in aliasing. -/
def und := ascii "und"
def normalize (s : Text) := if s = und then some (Canonical.normalized s) else Canonical.canonical s

def request : Resolution := ⟨und,und,normalize,rfl,rfl,rfl⟩
theorem valid : Language.Necessary und ∧ Language.parts und = (und,[]) ∧
    Language.language und = true ∧ Canonical.normalized und = und :=
  ⟨Canonical.envelope rfl,rfl,rfl,rfl⟩

def built (d : Resolution) (p : ObjectId) (h : Heap S) := (result p h [d.tag]).2

structure SingleRequest (d : Resolution) (p : ObjectId) (h : Heap S) : Prop where
  array : Canonical.Created p h [d.tag]
  read : ∀ call ops, Traversed d.normalize call ops (built d p h)
    h.nodes.length [d.tag] [d.name]
  bound : (output p [d.tag]).own lengthKey = some (Arrays.lengthDesc 1 true)
  head : (output p [d.tag]).own (indexKey 0) = some (.fresh (text d.tag))
  beyond : (output p [d.tag]).own (indexKey 1) = none

theorem singleton (d : Resolution) (p : ObjectId) (h : Heap S) : SingleRequest d p h := by
  have size : [d.tag].length ≤ Arrays.maxLength := by change 1 ≤ Arrays.maxLength; decide
  have made := Canonical.created p h size
  exact ⟨made,fun call ops => ResolvedRequest.traversed (raw:=[d.tag]) call ops made.node size
    (ResolvedRequest.repeated d.translated 0) (d.values 0),rfl,rfl,rfl⟩

def options (h : Heap S) := (h.allocate {}).2

theorem omitted (call : Calls S) (h : Heap S) :
    LocaleEntry.prepare (ArrayCallback.Dense.base call) h .undef =
      some (.normal h.nodes.length,options h) := rfl

theorem isolated (call : Calls S) (h : Heap S) (k : Key) :
    Get call (options h) h.nodes.length k (.object h.nodes.length) 2 (.normal .undef,options h) :=
  ⟨none,.missing (Heap.node_allocate h {}) rfl rfl,.absent⟩

theorem defaults {A : Type} {s : Service} (absent : s ≠ .display)
    (call : Calls S) (h : Heap S) (after : Heap S → Option (Outcome S A)) (keys : List Key) :
    Options.inspect s call h.nodes.length after keys (options h) = after (options h) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    have e : Options.expected s k = .undef := by
      rw [Options.expected,ite_eq_right (fun hit => absent hit.1)]
    rw [Options.inspect,get_iff.mp (isolated call h k),e]
    exact ih

end JsProof.Objects.Intl.BareTag
