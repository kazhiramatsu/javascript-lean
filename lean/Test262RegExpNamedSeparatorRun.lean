import Test262RegExpNamedSeparatorCall
import Test262RegExpMatchSlots

/-! Evaluate the actual separator and compare the dense array of text
and undefined entries. Read undefined from the immutable global data
property after split completes, before creating the expected array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpNamedSeparator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open StringFlags (Realm create)
open RegExpTextSeparator (Source)
open RegExpTextSeparator (lookup looked methodId)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpIndexView (absentName)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)

abbrev Row := RegExpTextSeparator.Row
abbrev Program := List Row

def initial : World :=
  let h := RegExpTextSeparator.initial
  let root := (h.node globalId).getD {}
  h.setNode globalId (root.put (PrimitiveHome.key "undefined") (.data .undef false false false))

def step (h : World) (r : Row) : Option World := do
  let t ← RegExpTextSeparator.lookup h r.value
  let (p,i,u) ← make r.operand t
  let (a,z) ← split u r.operand p i r.subject
  guard (absentName.check z)
  checkArray z a r.expected

def Step (h : World) (r : Row) (w : World) :=
  ∃ t p i u a z,
    StringSplit.Lookup h StringSplit.splitKey (.object methodId) r.value t ∧
    Created r.operand t p i u ∧ Applied u r.operand p i r.subject a z ∧
    absentName.Read z ∧ ComparedTo z a r.expected w

theorem stepped (ok : step h r = some w) : Step h r w := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,fresh,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,z⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,p,i,u,a,z,looked read,created fresh,applied args,
    Lookup.read (GeneratorMeta.guarded found),compared done⟩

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

end JsProof.Test262.RegExpNamedSeparator
