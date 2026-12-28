import Test262TypedViewLengthGet

/-!
The allocation outcome is an input to every resize. Process both branches
at the current point in the script. A refusal preserves the byte length and
the previous expected value unless the catch block explicitly overwrites it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout bufferId targetId target)
open TypedArrayResize (Size)
open TypedArrayFamily (Family Features)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open Resizable (Block)
open KeyedTable.Read (take text word Reader Atom)
open IteratorResize.Read (nat)
open Assignments (ascii)

def Formula.eval (width : Nat) : Formula → Nat
  | .literal n => n
  | .units n => width*n

def assign (l : Layout) (prior : Option Nat) (x : Option Formula) :=
  match x with
  | none => prior
  | some v => some (v.eval l.kind.bytes)

def check (l : Layout) (limit : Nat) : Nat → Option Nat → List Step → Bool
  | _,_,[] => true
  | size,_,.declare seed :: rest => check l limit size (assign l none seed) rest
  | size,prior,.expect field value :: rest =>
    decide (assign l prior value = some (field.read l size)) &&
      check l limit size prior rest
  | size,prior,.attempt req yes no :: rest =>
    match req.index l.kind with
    | .error _ => false
    | .ok n => (req.valid && decide (n ≤ limit)) &&
        (check l limit n (assign l prior yes) rest &&
        check l limit size (assign l prior no) rest)

inductive Safe (l : Layout) : Block → Option Nat → List Step → Prop where
  | done : Safe l block prior []
  | declare : Safe l block (assign l none seed) rest →
      Safe l block prior (.declare seed :: rest)
  | expect : assign l prior value = some (field.read l block.size) →
      GetNumber l block.size field (field.read l block.size) →
      Safe l block prior rest → Safe l block prior (.expect field value :: rest)
  | attempt : req.valid = true → req.index l.kind = .ok n →
      DataViews.toIndex (req.numeric l.kind) = .ok n → n ≤ block.maximum →
      Resizable.Resize bufferId block n true (true,Resizable.resized bufferId block n) →
      Resizable.Resize bufferId block n false (false,block) →
      Safe l (Resizable.resized bufferId block n) (assign l prior yes) rest →
      Safe l block (assign l prior no) rest →
      Safe l block prior (.attempt req yes no :: rest)

variable {l : Layout} {b : Block} {x : Option Nat} {steps : List Step}

theorem safe : check l b.maximum b.size x steps = true → Safe l b x steps := by
  induction steps generalizing b x with
  | nil => exact fun _ => .done
  | cons op rest ih =>
    intro ok
    cases op with
    | declare init => exact .declare (ih ok)
    | expect field val =>
      obtain ⟨tested,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .expect (of_decide_eq_true tested) (getter l b.size field) (ih tail)
    | attempt req yes no =>
      rw [check] at ok
      cases idx : req.index l.kind with
      | error bad => rw [idx] at ok;cases ok
      | ok n =>
        rw [idx] at ok
        obtain ⟨setup,runs⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨valid,short⟩ := Bool.and_eq_true_iff.mp setup
        obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp runs
        have room := of_decide_eq_true short
        exact .attempt valid idx ((TypedArrayResize.exact_index valid _).trans idx)
          room (.transferred room) (.unavailable room)
          (ih (b:=Resizable.resized bufferId b n) first) (ih second)

theorem Safe.checked (ok : Safe l b x steps) : check l b.maximum b.size x steps = true := by
  induction ok with
  | done => rfl
  | declare _ tail => exact tail
  | expect equal _ _ tail => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true equal,tail⟩
  | attempt valid idx _ room _ _ _ _ first second =>
    rw [check,idx]
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨valid,decide_eq_true room⟩,Bool.and_eq_true_iff.mpr ⟨first,second⟩⟩

theorem check_iff : check l b.maximum b.size x steps = true ↔ Safe l b x steps :=
  ⟨safe,Safe.checked⟩

-- A schedule is consumed only at a resize, including one in which
-- the requested byte length happens to equal the current byte length.
inductive Execution (l : Layout) :
    Block → Option Nat → List Step → List Bool → Block → Option Nat → Prop where
  | done : Execution l block prior [] [] block prior
  | declare : Execution l block (assign l none seed) rest schedule last value →
      Execution l block prior (.declare seed :: rest) schedule last value
  | expect : assign l prior expected = some amount → GetNumber l block.size field amount →
      Execution l block prior rest schedule last value →
      Execution l block prior (.expect field expected :: rest) schedule last value
  | attempt : DataViews.toIndex (req.numeric l.kind) = .ok n →
      Resizable.Resize bufferId block n allowed (allowed,toBlock) →
      Execution l toBlock (assign l prior (if allowed then yes else no)) rest schedule last value →
      Execution l block prior (.attempt req yes no :: rest) (allowed::schedule) last value

def attempts : List Step → Nat
  | [] => 0
  | .attempt .. :: rest => attempts rest + 1
  | _::rest => attempts rest

theorem Safe.runs (ok : Safe l b x steps) {schedule : List Bool}
    (size : schedule.length = attempts steps) :
    ∃ t v, Execution l b x steps schedule t v := by
  induction ok generalizing schedule with
  | done =>
    cases schedule with
    | nil => exact ⟨_,_,.done⟩
    | cons => cases size
  | declare _ ih =>
    obtain ⟨t,v,path⟩ := ih size
    exact ⟨t,v,.declare path⟩
  | expect eq get _ ih =>
    obtain ⟨t,v,path⟩ := ih size
    exact ⟨t,v,.expect eq get path⟩
  | attempt _ _ idx _ yes no _ _ first second =>
    cases schedule with
    | nil => cases size
    | cons bit tail =>
      cases bit with
      | true =>
        obtain ⟨t,v,path⟩ := first (Nat.succ.inj size)
        exact ⟨t,v,.attempt idx yes path⟩
      | false =>
        obtain ⟨t,v,path⟩ := second (Nat.succ.inj size)
        exact ⟨t,v,.attempt idx no path⟩
end JsProof.Test262.TypedViewLength
