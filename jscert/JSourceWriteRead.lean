import JSourceWriteSetup

/-! Compare the earlier rule on the corrected post-state, one test at
    a time. The independent setup bit is needed for reachability.
    Both the own descriptor and the Get result are checked. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {old : Descriptor} {i : Nat}

variable {str word : Text} {p : Setup} {a : Assertion} {x : Datum}
  {program : StringExotic.Program} {helpers : Bool} {l : E .t_object_loc}


def StringWrite.line (p : Setup) (a : Assertion) : Bool :=
  match StringReplay.resolved a with
  | none => false
  | some k => StringWrite.stable (StringGet.table p) p.text k

def StringWrite.reads (program : StringExotic.Program) :=
  program.tests.map (StringWrite.line program.setup)

theorem StringWrite.line_iff (f : StringAdd.Frame cfg cx mode p post l)
    (receipt : StringGet.Certified cfg post cx l p a) :
    StringWrite.line p a = true ↔ StringGet.Paired cfg post cx l p a := by
  have frame := StringDefine.to_read (StringAdd.frame_iff.mp f)
  constructor
  · intro stable
    obtain ⟨k,valid,d,x,checked⟩ := receipt
    rw [StringWrite.line,checked.key] at stable
    have same := (StringWrite.stable_iff f.size).mp stable
    have descriptor : StringIndex.own p.text (StringGet.table p) (.string k) = d :=
      (StringOwn.total frame.heap.layout valid cfg cx d).mp
        ⟨_,StringOwn.returns frame.heap.layout valid cfg cx,
          (checked.own _).mp (StringOwn.returns frame.heap.layout valid cfg cx)⟩
    exact ⟨k,valid,d,x,checked,fun _ => StringGet.prior_own frame.heap valid
      (same.trans (congrArg some descriptor)),fun out =>
        (StringGet.matching frame.heap valid same out).trans (checked.returned out)⟩
  · rintro ⟨k,valid,d,x,checked,_,before⟩
    rw [StringWrite.line,checked.key]
    exact (StringWrite.get_iff (cfg:=cfg) (cx:=cx) frame.heap valid).mpr
      fun out => (before out).trans (checked.returned out).symm

theorem StringWrite.read_at (f : StringAdd.Frame cfg cx mode program.setup post l)
    (receipt : StringGet.Certified cfg post cx l program.setup a)
    (atIndex : program.tests[i]? = some a) :
    (StringWrite.reads program)[i]? = some true ↔
      StringGet.Paired cfg post cx l program.setup a := by
  rw [StringWrite.reads,List.getElem?_map,atIndex,Option.map_some,Option.some.injEq]
  exact StringWrite.line_iff f receipt

theorem StringWrite.every (f : StringAdd.Frame cfg cx mode program.setup post l)
    (receipts : ∀ (i : Nat) a, program.tests[i]? = some a →
      StringGet.Certified cfg post cx l program.setup a) :
    StringWrite.reads program = List.replicate program.tests.length true ↔
      ∀ (i : Nat) a, program.tests[i]? = some a → StringGet.Paired cfg post cx l program.setup a := by
  constructor
  · intro all i a seen
    apply (StringWrite.read_at f (receipts i a seen) seen).mp
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp seen
    rw [all,List.getElem?_replicate,ite_eq_left bound]
  intro checked
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_replicate]
  split
  next bound =>
    have seen := List.getElem?_eq_getElem bound
    exact (StringWrite.read_at f (receipts i _ seen) seen).mpr (checked i _ seen)
  next bound =>
    simp only [StringWrite.reads,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_lt bound),
      Option.map_none]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.line_iff
#print axioms JsProof.JSCert.Source.StringWrite.read_at
#print axioms JsProof.JSCert.Source.StringWrite.every
