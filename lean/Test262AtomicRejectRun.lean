import Test262AtomicCell
import Test262TemplateValuesLex

/-!
All mutable private factory forms including length-tracking resizable views. The name substitution reads a concrete constructor data descriptor. Failure at the integer validation gate is independent of the chosen factory, the index coercion and all subsequent operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicReject
open Objects.TypedArrays (Element)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open TypedArrayFamily (Factory)
open AtomicAccess (Read)

structure Program where
  op : AtomicAccess.Op
  args : List Nat
  left : Text
  right : Text
  deriving Lean.ToExpr, Repr

def arguments : AtomicAccess.Op → List Nat
  | .load => [0]
  | .compareExchange => [0,0,0]
  | _ => [0,1]

def headText (op : AtomicAccess.Op) : Text := ascii ("Atomics." ++ op.name ++ "(new ")

def tailText (op : AtomicAccess.Op) : Text :=
  ascii (match op with
    | .load => "(buffer), 0) throws TypeError"
    | .compareExchange => "(buffer), 0, 0, 0) throws TypeError"
    | _ => "(buffer), 0, 1) throws TypeError")

def Program.ready (p : Program) :=
  !p.op.waitable && decide (p.args = arguments p.op) &&
    decide (p.left = headText p.op) && decide (p.right = tailText p.op)

def Program.diagnostic (p : Program) (e : Element) :=
  p.left ++ Assignments.ascii e.name ++ p.right

def elements := AtomicAccess.Roster.nonInteger.elements
def makers := AtomicCell.Source.numeric.factories
def positions := makers.flatMap fun f => elements.map (fun e => (f,e))
def reports (p : Program) :=
  positions.map fun (f,e) => (f,e,p.diagnostic e)

def run (_strict : Bool) (p : Program) : Option (List (Factory × Element × Text)) :=
  if p.ready then some (reports p) else none

structure Runs (_strict : Bool) (p : Program) (last : List (Factory × Element × Text)) : Prop where
  integerOperation : p.op.waitable = false
  shape : p.args = arguments p.op
  first : p.left = headText p.op
  final : p.right = tailText p.op
  reports : last = AtomicReject.reports p

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next ready =>
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ready
      obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp a
      obtain ⟨e,f⟩ := (Bool.and_eq_true _ _).mp c
      have no : p.op.waitable = false := by cases h : p.op.waitable <;> rw [h] at e <;> cases e
      exact ⟨no,of_decide_eq_true f,of_decide_eq_true d,of_decide_eq_true b,(Option.some.inj ok).symm⟩
    · cases ok
  · intro ok
    rw [Program.ready,ok.integerOperation,decide_eq_true ok.shape,decide_eq_true ok.first,
      decide_eq_true ok.final,ok.reports]
    rfl

theorem Runs.count (ok : Runs strict p last) : last.length = 32 := by
  rw [ok.reports,AtomicReject.reports,List.length_map]
  rfl

theorem invalid (op : AtomicAccess.Op) (member : e ∈ elements) : op.accepts e = false := by
  change e ∈ [Element.float64,.float32,.float16,.clamped] at member
  cases member with
  | head => rfl
  | tail _ more =>
    cases more with
    | head => rfl
    | tail _ more =>
      cases more with
      | head => rfl
      | tail _ more =>
        cases more with
        | head => rfl
        | tail _ empty => cases empty

def target (e : Element) (maker : Factory) : AtomicAccess.Target :=
  ⟨some (AtomicCell.layout e maker),false⟩

theorem rejects (op : AtomicAccess.Op) (member : e ∈ elements) (maker : Factory) :
    AtomicAccess.validate op (target e maker) = none := by
  cases ok : AtomicAccess.validate op (target e maker) with
  | none => rfl
  | some c =>
    obtain ⟨record,_,yes,_⟩ := AtomicAccess.checked_iff.mp ok
    have eq : c.record = AtomicCell.layout e maker := (Option.some.inj record).symm
    rw [eq] at yes
    exact Bool.noConfusion ((invalid op member).symm.trans yes)

theorem Runs.effect (ok : Runs strict p last) (chosen : maker ∈ makers) (member : e ∈ elements) :
    TypedArraySetup.perform (TypedArraySetup.plan (4*e.bytes) maker) ⟨0,0⟩ =
      some ⟨4*e.bytes,TypedArraySetup.maximum (4*e.bytes) maker⟩ ∧
    (AtomicCell.layout e maker).length = some 4 ∧
    TypedArrayFamily.own e .constructor (.named "name") =
      some (.data (TypedArrayBrands.string e.name) false false true) ∧
    p.diagnostic e = headText p.op ++ Assignments.ascii e.name ++ tailText p.op ∧
    ∀ (S A : Type) (request : AtomicAccess.Request S)
      (resume : AtomicAccess.Location → S → Except AtomicAccess.Fault A × S) s,
      AtomicAccess.invoke p.op (target e maker) request resume s = (.error .typeError,s) := by
  obtain ⟨plan,count⟩ := AtomicCell.configured .numeric chosen e
  refine ⟨plan,count,rfl,?_,?_⟩
  · rw [Program.diagnostic,ok.first,ok.final]
  · intro S A request resume s
    exact AtomicAccess.stopped
      (AtomicAccess.before_index (rejects p.op member maker) request s) resume

end JsProof.Test262.AtomicReject
