import Test262GlobalPrimitiveInspect

/-!
The named programs retain the expectations stated by the source. A bare identifier delete belongs only to the sloppy fragment. The one direct eval accepts exactly a variable declaration without an initializer. Its empty completion becomes undefined at the eval boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)

inductive Mode where
  | both
  | sloppy
  | strict
  | direct
  deriving DecidableEq, Lean.ToExpr

def Mode.allows (m : Mode) (strict : Bool) : Bool :=
  match m with
  | .both | .direct => true
  | .strict => strict
  | .sloppy => !strict

inductive Program where
  | fields (x : Name) (w e c : Bool)
  | infinity (tag : Text) (finite nan : Bool)
  | refused (x : Name) (tag : Text)
  | removed (x : Name) (answer : Bool)
  | hidden (x : Name)
  | missing (v : Nat) (tag : Text)
  | chain (v expected : Nat)
  | throughAlias (v : Nat)
  | evaluated (tag source : Text)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .fields .. | .infinity .. | .hidden _ => .both
  | .refused .. | .removed .. | .missing .. | .chain .. => .sloppy
  | .throughAlias _ => .strict
  | .evaluated .. => .direct

def num (v : Nat) : V := .primitive (.number (.ofNat v))

def Program.Agrees : Program → Prop
  | .fields x w e c =>
      Field.bit x.fixed .writable = w ∧ Field.bit x.fixed .enumerable = e ∧
      Field.bit x.fixed .configurable = c
  | .infinity tag finite nan =>
      kind Name.infinity.value = tag ∧
      NumberOps.isFinite Name.infinity.value = finite ∧
      NumberOps.isNaN Name.infinity.value = nan
  | .refused x tag => kind x.value ≠ tag
  | .removed _ ans => ans = false
  | .hidden _ => True
  | .missing _ tag => kind .undef = tag
  | .chain v e => num v = num e
  | .throughAlias _ => True
  | .evaluated tag src => kind .undef = tag ∧ src = ascii "var x"

instance (p : Program) : Decidable p.Agrees := by
  cases p <;> unfold Program.Agrees <;> infer_instance

def approved (mode : Mode) (p : Program) : Bool := decide (p.mode = mode ∧ p.Agrees)

def EvalVar (strict : Bool) (src : Text) (out : Outcome (Option Text) V) : Prop :=
  src = ascii "var x" ∧
  (locked .undef).own Variable.evalVar.key = none ∧ (locked .undef).extensible = true ∧
  let locals : TopLevel.Versions := if strict then [(Variable.evalVar.key,.mk (some .undef) true)] else []
  let completion : Option V := none
  out = (.normal (completion.getD .undef),evalHeap strict) ∧
  (if strict then
     TopLevel.find Variable.evalVar.key locals = some ⟨some .undef,true⟩ ∧
       (evalHeap strict).nodes = (root .undef).nodes
   else
     TopLevel.find Variable.evalVar.key locals = none ∧
       ∃ o, (evalHeap strict).node 0 = some o ∧
         o.own Variable.evalVar.key = some (.fresh .undef))

theorem eval_var (strict : Bool) :
    EvalVar strict (ascii "var x") (.normal .undef,evalHeap strict) := by
  refine ⟨rfl,declare_fresh _ _,rfl,rfl,?_⟩
  cases strict
  · exact ⟨rfl,holder .undef .evalVar true,rfl,Object.own_put _ _ _⟩
  · exact ⟨by decide +kernel,rfl⟩

def Effect (strict : Bool) (call : Calls (Option Text)) (proto : Option ObjectId) :
    Program → Store → Prop
  | .fields x ..,t =>
    let h := declare x .desc
    let pair := h.allocate (packet proto x)
    Fixed x h 0 ∧ h.node pair.1 = none ∧ Committed x .desc (.object pair.1) pair.2 t ∧
      ∀ f : Field, Get call t pair.1 (varKey f.label) (.object pair.1) 1
        (.normal (.primitive (.flag (Field.bit x.fixed f))),t)
  | .infinity ..,t =>
    t = numeric ∧ Get call t 0 Name.infinity.key (.object 0) 1 (.normal (.primitive Name.infinity.value),t) ∧
    Get call t 0 (varKey "Number") (.object 0) 1 (.normal (.object 1),t) ∧
    Get call t 1 (varKey "POSITIVE_INFINITY") (.object 1) 1
      (.normal (.primitive Name.infinity.value),t)
  | .refused x _,t =>
    Assign x (root x) 0 strict (.primitive (.flag true)) call (.normal (.primitive (.flag true)),t) ∧
    Get call t 0 x.key (.object 0) 1 (.normal (.primitive x.value),t)
  | .removed x _,t => strict = false ∧ Deletion.remove (root x) 0 x.key = some (.normal false,t)
  | .hidden x,t => ∃ ks, Iterated x ks t
  | .missing v _,t =>
    Assign .undef (declare .undef .missing) 0 strict (num v) call (.normal (num v),t) ∧
    Get call t 0 Name.undef.key (.object 0) 1 (.normal .undef,t) ∧
    Get call t 0 Variable.missing.key (.object 0) 1 (.normal .undef,t)
  | .chain v _,t =>
    let h := declare .undef .fresh
    Assign .undef h 0 strict (num v) call (.normal (num v),h) ∧ Committed .undef .fresh (num v) h t
  | .throughAlias v,t =>
    Committed .undef .global (.object 0) (declare .undef .global) t ∧
    Assign .undef t 0 strict (num v) call (.typeError,t) ∧
    Get call t 0 Name.undef.key (.object 0) 1 (.normal .undef,t)
  | .evaluated _ src,t =>
    Get call (root .undef) 0 Name.undef.key (.object 0) 1 (.normal .undef,root .undef) ∧
    EvalVar strict src (.normal .undef,t) ∧
    Get call t 0 Name.undef.key (.object 0) 1 (.normal .undef,t)

end JsProof.Test262.GlobalPrimitive
