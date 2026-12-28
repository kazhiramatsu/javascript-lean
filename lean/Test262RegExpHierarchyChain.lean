import Test262RegExpHierarchyTag

/-! A fresh property on an intrinsic prototype is observable on
every descendant. Require both the previous absence and the exact
owner and descriptor of the later successful access. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHierarchy
open Objects
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved resolve)
open RegExpMatchReject (put written)
open RegExpKind (Family)

inductive Reference where
  | global (f : Family)
  | originOf (f : Family)
  | result
  deriving Repr, Lean.ToExpr

def Reference.id : Reference → ObjectId
  | .global f => f.id
  | .originOf f => f.origin
  | .result => sample.id

def Reference.reads : Reference → List Lookup
  | .global f => [f.global]
  | .originOf f => path f
  | .result => []

def Reference.heap : Reference → World
  | .result => sample.heap
  | _ => initial.heap

structure Probe where
  holder : Family
  source : Reference
  property : String
  value : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

namespace Probe
def before (p : Probe) := p.source.heap
def field (p : Probe) := key p.property
def valueOf (n : Nat) := Objects.Value.primitive (.number (.ofNat n))
def owner (p : Probe) := p.holder.origin
def target (p : Probe) := p.source.id
def expectedRead (p : Probe) := Lookup.mk p.target p.field (valueOf p.expected)
def stored (p : Probe) := Descriptor.data (valueOf p.value) true true true

def run (p : Probe) : Bool :=
  resolve p.before (path p.holder) &&
  decide (search p.before p.target p.field 3 = some none) &&
  match put p.before p.owner p.field (valueOf p.value) with
  | none => false
  | some t =>
    resolve t p.source.reads && decide (Lineage.contains t p.target p.owner = some true) &&
    decide (search t p.target p.field 3 = some (some ⟨p.owner,p.stored⟩)) &&
    p.expectedRead.check t

structure Done (p : Probe) (t : World) : Prop where
  made : p.source = .result → Created
  named : Resolved p.before (path p.holder)
  fresh : Search p.before p.target p.field 3 none
  written : Objects.Set getter p.before p.owner p.field (valueOf p.value) (.object p.owner) 3
    (.normal true,t)
  bound : Resolved t p.source.reads
  inherited : Reach t p.target p.owner
  retrieved : Search t p.target p.field 3 (some ⟨p.owner,p.stored⟩)
  observed : p.expectedRead.Read t

end Probe

theorem Probe.performed {p : Probe} (ok : p.run = true) : ∃ t, p.Done t := by
  obtain ⟨prior,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lhs,old⟩ := Bool.and_eq_true_iff.mp prior
  split at ok
  · cases ok
  next t changed =>
    obtain ⟨pre,seen⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨root,found⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨rhs,ancestor⟩ := Bool.and_eq_true_iff.mp root
    exact ⟨t,fun _ => created,resolved lhs,search_iff.mpr (of_decide_eq_true old),written changed,
      resolved rhs,(Lineage.contains_iff (of_decide_eq_true ancestor)).mp rfl,
      search_iff.mpr (of_decide_eq_true found),Lookup.read seen⟩

end JsProof.Test262.RegExpHierarchy
