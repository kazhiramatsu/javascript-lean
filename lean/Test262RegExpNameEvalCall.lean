import ObjectRegExpEvalName
import Test262RegExpLineRealm

/-! assert.throws reads SyntaxError, evaluates the ordinary arrow
closure argument and runs its only expression, a direct eval call.
The observed error must inherit the selected constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameEval
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpInvalid (syntaxCtor syntaxName syntaxPrototype)
open RegExpIterator (functionPrototype)
open JsProof.Test262.RegExpLine (evalName)
open RegExpMatch (Lookup)
open RegExpLiteralName (bad Raised)

def arrow (h : World) := h.allocate (proto functionPrototype)
def next (h : World) := (arrow h).2.allocate (RegExpFault.fault syntaxPrototype)
def inherited (i : ObjectId) : Lookup := ⟨i,PrimitiveHome.key "constructor",.object syntaxCtor⟩

def checkOne (h : World) (s : Text) :=
  (Strings.allowed s && bad s) && (syntaxName.check h && evalName.check (arrow h).2) &&
    (inherited (next h).1).check (next h).2

structure One (h : World) (s : Text) : Prop where
  script : Text.Representable s
  constructorRead : syntaxName.Read h
  callback : h.node (arrow h).1 = none ∧
    (arrow h).2.node (arrow h).1 = some (proto functionPrototype)
  eval : evalName.Read (arrow h).2
  failure : ∀ allow : Text → Bool, allow s = true →
    Raised allow s syntaxPrototype (arrow h).2 (next h).1 (next h).2
  distinct : (arrow h).1 ≠ (next h).1
  read : (inherited (next h).1).Read (next h).2

theorem checked (ok : checkOne h s = true) : One h s := by
  obtain ⟨path,read⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,names⟩ := Bool.and_eq_true_iff.mp path
  obtain ⟨valid,why⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨syntaxRead,evalRead⟩ := Bool.and_eq_true_iff.mp names
  refine ⟨Strings.allowed_iff.mp valid,Lookup.read syntaxRead,
    ⟨h.allocate_fresh (proto functionPrototype),h.node_allocate _⟩,Lookup.read evalRead,
    fun _ allowed => RegExpLiteralName.generated allowed why _ _,?_,Lookup.read read⟩
  intro eq
  have present : (arrow h).2.node (arrow h).1 = some (proto functionPrototype) :=
    h.node_allocate _
  have missing : (arrow h).2.node (next h).1 = none :=
    (arrow h).2.allocate_fresh (RegExpFault.fault syntaxPrototype)
  rw [eq,missing] at present
  cases present

theorem fresh (h : World) : h.node (next h).1 = none := by
  cases hit : h.node (next h).1 with
  | none => rfl
  | some o =>
    have keep := Heap.allocate_preserves hit (proto functionPrototype)
    have new : (arrow h).2.node (next h).1 = none :=
      (arrow h).2.allocate_fresh (RegExpFault.fault syntaxPrototype)
    have contra := keep.symm.trans new
    cases contra

theorem kept {h : World} (old : h.node i = some o) : (next h).2.node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves old _) _

end JsProof.Test262.RegExpNameEval
