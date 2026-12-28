import Test262RegExpTextSeparatorCall
import Test262RegExpGroupViewArrays
import Test262WorldReplay

/-! Evaluate the primitive receiver and obtain its split method
before constructing the regexp argument. The actual split array
and the expected literal are allocated separately. Retain all
intermediate allocations for subsequent comparisons. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTextSeparator
open Objects
open StringScripts (World State getter)
open Values (Text)
open StringFlags (Realm create)
open RegExpContext (Literal)
open Objects.RegExpContext (Rule)
open Values (Datum)
open RegExpGroupView (checkArray ComparedTo compared)

structure Row where
  subject : Text
  separator : Text
  expected : List Datum
  deriving Lean.ToExpr

abbrev Program := List Row
def Row.value (r : Row) := Objects.Value.primitive (.text r.subject)
def Row.operand (r : Row) : Source := ⟨r.separator,false,false⟩

def step (h : World) (r : Row) : Option World := do
  let t ← lookup h r.value
  let (p,i,u) ← make r.operand t
  let (a,z) ← split u r.operand p i r.value .undef
  checkArray z a r.expected

def Step (h : World) (r : Row) (w : World) :=
  ∃ t p i u a z,
    StringSplit.Lookup h StringSplit.splitKey (.object methodId) r.value t ∧
    Created r.operand t p i u ∧ Applied u r.operand p i r.value .undef a z ∧
    ComparedTo z a r.expected w

theorem stepped (ok : step h r = some w) : Step h r w := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,fresh,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,z⟩,args,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,p,i,u,a,z,looked read,created fresh,applied args,compared done⟩

abbrev run := WorldReplay.run step

inductive Runs : World → Program → World → Prop where
  | done : Runs h [] h
  | next : Step h r t → Runs t tail u → Runs h (r::tail) u

theorem runs (ok : run h rows = some u) : Runs h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨t,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih tail)

def check (rows : Program) := !rows.isEmpty && (run initial rows).isSome

def Verified (rows : Program) := rows ≠ [] ∧ ∃ u, Runs initial rows u

theorem verified (ok : check rows = true) : Verified rows := by
  obtain ⟨nonempty,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(by intro no;rw [no] at nonempty;cases nonempty),?_⟩
  cases result : run initial rows with
  | none => rw [result] at hit;cases hit
  | some h => exact ⟨h,runs result⟩

end JsProof.Test262.RegExpTextSeparator
