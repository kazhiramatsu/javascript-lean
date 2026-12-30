import ObjectIntlDurationProjection
import ObjectIntlCanonicalList
import Test262IntlDurationRejectState

/-!
Keep allocation and method brand independent of the requested tag. The constructor's argument is either the explicit string en, an empty locale list, or omitted. An omitted options object starts with the null prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Store)
open Intl.Duration.Styles
open Intl.Digits.Access (Entries Walk plain literal)
open Intl.Options (ascii)
open IntlUnboundMethods (API installed)
open IntlBrand (r)
open GeneratorMeta (key)

inductive Request where
  | omitted | empty | en
  deriving Repr, Lean.ToExpr, DecidableEq

def Request.tags : Request → List Text
  | .en => [ascii "en"]
  | _ => []

def service : API := .durationResults

structure Allocated (q : Request) : Prop where
  chosen : Intl.Canonical.Selected [] q.tags q.tags
  created : Intl.instanceAt IntlUnboundMethods.ops (fun _ => r.holder) r.ctor service.frame =
    some (.normal 11,service.created)

theorem allocated (q : Request) : Allocated q := by
  refine ⟨Intl.Canonical.selected ?_,rfl⟩
  cases q <;> kernel_rfl

abbrev Bag := Option Entries
def object : Bag → Object
  | none => {}
  | some entries => literal entries

def atOptions (x : Bag) : Store := (service.created.allocate (object x)).2
def optionsId := service.created.nodes.length

theorem stable (x : Bag) : IntlDurationReject.Stable service (atOptions x) :=
  (IntlDurationReject.stable service).allocate _

theorem options {x : Bag} {two : Bool} {a : Answer}
    (eq : resolve (object x) two = some a) :
    Observed (atOptions x) optionsId (object x) two a := by
  have node := Heap.node_allocate service.created (object x)
  cases x with
  | some entries => exact observed node (stable _).root (plain entries) eq
  | none =>
    refine ⟨node,resolved eq,?_⟩
    intro call
    suffices ∀ ks, Walk call (atOptions none) optionsId (object none) ks from this a.reads
    intro ks
    induction ks with
    | nil => exact .done
    | cons k ks ih => exact .next ⟨none,.missing node rfl rfl,.absent⟩ ih

structure Called (x : Bag) : Prop where
  read : ∀ call, Get call (atOptions x) 11 (key service.name) (.object 11) 2
    (.normal (.object r.function),atOptions x)
  entry : ∀ A (k : Intl.Entry.After Unit A),
    Intl.enter service.slots service.service.name (.object 11) [] (atOptions x) k =
      k 11 [] (atOptions x)

theorem called (x : Bag) : Called x := by
  refine ⟨fun _ => ?_,fun _ k => Intl.accepts ((installed service).branded IntlBrand.empty) k⟩
  exact ⟨_,.parent (stable x).receiver rfl rfl (.own (stable x).parent (Object.own_put _ _ _)),.data⟩

end JsProof.Test262.IntlDurationStyles
