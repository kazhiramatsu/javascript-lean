import ObjectWriteProbeFrame
import Test262DescriptorProbe
import Test262ArrayPrototypeIndexRead
import ObjectDate

/-!
A fresh Date object has no own fields used by ToPropertyDescriptor.
The writable flag is inherited. Varying the internal date value cannot
change any of the observed property operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DateInheritedProperty
open Objects Values Objects.Dates
open Objects.Properties (Field Fields defineProperty)
open EnumerateOwnFlag (fresh hooks)
open ArrayLengthRestore (Memory)

structure Program where
  name : Text
  assigned : Bool
  expected : Bool
  deriving Repr, Lean.ToExpr

def Program.key (p : Program) := Key.string p.name

def start : Memory := ⟨[{},fresh,fresh],()⟩
def flag (b : Bool) := Objects.Value.primitive (.flag b)
def key := Field.writable.key
def proto (b : Bool) := fresh.put key (.fresh (flag b))
def modified (b : Bool) := start.setNode 2 (proto b)
def object : Object := {prototype := some 2}
def birth (b : Bool) (x : Epoch) := (World.mk (modified b) (fun _ => none)).push object (some x)
def ready (b : Bool) := (modified b).allocate object |>.2
def fields (b : Bool) : Fields := {writable := some b}
def data (b : Bool) := Descriptor.data (.primitive .undef) b false false
def installed (p : Program) := (ready p.assigned).setNode 1 (fresh.put p.key (data p.assigned))

theorem prepared (b : Bool) :
    Set hooks.call start 2 key (flag b) (.object 2) 3 (.normal true,modified b) ∧
    (∀ x : Epoch, (birth b x).heap = ready b ∧ (birth b x).internal 3 = some x ∧
      (birth b x).heap.node 3 = some object) ∧
    (ready b).node 2 = some (proto b) ∧ object.own key = none ∧
    Get hooks.call (ready b) 3 key (.object 3) 3 (.normal (flag b),ready b) ∧
    Objects.Properties.toDescriptor hooks (ready b) 3 (.object 3) =
      some (.normal (fields b),ready b) := by
  cases b <;> exact ⟨set_iff.mpr rfl,fun _ => ⟨rfl,rfl,rfl⟩,rfl,rfl,get_iff.mpr rfl,rfl⟩

theorem defined (p : Program) :
    defineProperty .object hooks (ready p.assigned) 3 (.object 1) p.key (.object 3) =
      some (.normal (.object 1),installed p) := by
  rw [Objects.Properties.after_conversion (prepared p.assigned).2.2.2.2.2]
  rfl

def observe (p : Program) : Option Bool := do
  let (.normal (.object 1),h) ←
    defineProperty .object hooks (ready p.assigned) 3 (.object 1) p.key (.object 3) | none
  let o ← h.node 1
  let .data _ w _ _ ← o.own p.key | none
  return w

def check (p : Program) := decide (observe p = some p.expected)

def trial := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))

def Probed (p : Program) : Prop :=
  ∃ t o z last, DescriptorScripts.trial (.primitive .undef) = some trial ∧
    Test262.Properties.WriteProbe hooks.call (installed p) 1 p.key (.primitive .undef)
      trial p.expected t ∧ t.node 1 = some o ∧ o.own p.key = some (data p.expected) ∧
    Deletion.Removed t 2 key (.normal true,z) ∧ z.node 2 = some last ∧
    last.own key = none ∧ z.node 1 = some o ∧ z.node 3 = some object

theorem probed (p : Program) (eq : p.assigned = p.expected) : Probed p := by
  have node : (installed p).node 1 = some (fresh.put p.key (data p.assigned)) := rfl
  have ne : Objects.Value.primitive .undef ≠ trial := by intro bad;cases bad
  obtain ⟨t,o,ran,final,own,frame,_⟩ :=
    Test262.Properties.write_probe_frame hooks.call node (fresh.own_put p.key (data p.assigned)) ne
  have found : t.node 2 = some (proto p.assigned) := (frame 2 (by decide)).trans rfl
  have freshDate : t.node 3 = some object := (frame 3 (by decide)).trans rfl
  have clear := Deletion.Removed.erase found (fresh.own_put key (.fresh (flag p.assigned))) rfl
  obtain ⟨_,last,_,hit,absent,_⟩ := clear.gone
  unfold Probed
  rw [← eq]
  exact ⟨t,o,_,last,rfl,ran,final,own,clear,hit,absent,
    (clear.frame (other:=1) (by decide)).1.trans final,
    (clear.frame (other:=3) (by decide)).1.trans freshDate⟩

def Verified (p : Program) : Prop :=
  Set hooks.call start 2 key (flag p.assigned) (.object 2) 3 (.normal true,modified p.assigned) ∧
    (∀ x : Epoch, (birth p.assigned x).heap = ready p.assigned ∧
      (birth p.assigned x).internal 3 = some x ∧ (birth p.assigned x).heap.node 3 = some object) ∧
    Get hooks.call (ready p.assigned) 3 key (.object 3) 3 (.normal (flag p.assigned),ready p.assigned) ∧
    defineProperty .object hooks (ready p.assigned) 3 (.object 1) p.key (.object 3) =
      some (.normal (.object 1),installed p) ∧
    p.assigned = p.expected ∧ Probed p

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some p.expected := of_decide_eq_true ok
  unfold observe at result
  rw [defined] at result
  obtain ⟨_,hit,step⟩ := Assign.bind_some_iff.mp result
  cases hit
  obtain ⟨o,node,step⟩ := Assign.bind_some_iff.mp step
  have eq : o = fresh.put p.key (data p.assigned) := Option.some.inj (node.symm.trans rfl)
  subst o
  obtain ⟨d,own,done⟩ := Assign.bind_some_iff.mp step
  rw [Object.own_put] at own
  cases own
  have same : p.assigned = p.expected := Option.some.inj done
  obtain ⟨s,b,_,_,read,_⟩ := prepared p.assigned
  exact ⟨s,b,read,defined p,same,probed p same⟩

end JsProof.Test262.DateInheritedProperty
