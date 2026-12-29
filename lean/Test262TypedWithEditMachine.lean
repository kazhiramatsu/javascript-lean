import Test262TypedWithEditRead

/-!
One source mutation is performed by a primitive RHS assignment. The
callable is reached only by ordinary Get/Call with the original receiver.
The byte-backed execution in the next layer proves this edit is in bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedSetGate (isBig)
open TypedSetStore (Edit Edits Applied Concrete Memory Hooks State image recordEdit)
open TypedStaticStore (record)
open TypedArrayStates (targetId)
open TypedWith (Image Copied input)
open TypedSameType (Independent)
open TypedSpan (Every every)

local instance : DecidableEq (State Unit) := fun a b =>
  match a,b with
  | ⟨xs,d,()⟩,⟨ys,e,()⟩ =>
    if h : xs = ys ∧ d = e then isTrue (by obtain ⟨rfl,rfl⟩ := h;rfl)
    else isFalse (fun eq => h (by cases eq;exact ⟨rfl,rfl⟩))

def prim : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ => false⟩

def start : Memory Unit :=
  ⟨[{},({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 2)),{}],
    {data:=()}⟩

def Program.edit (p : Program) : Edit := ⟨p.write,p.stored,p.stored⟩
def Program.post (p : Program) := recordEdit start p.edit

def write (p : Program) (h : Memory Unit) :=
  prim.put (isBig p.family) h targetId p.write (.primitive p.stored)

def coerce (p : Program) : Conversion.Operations (State Unit) where
  get := prim.coerce.get
  callable _ v := decide (v = .object 2)
  call h fn self args := do
    guard (fn = .object 2 ∧ self = .object 1 ∧ args = [])
    Outcome.after (write p h) fun _ t => some (.normal (.primitive p.replacement),t)

def machine (p : Program) :=
  TypedRange.operations (fun h => if h.extra.detached then none else some p.initial.length)
    (coerce p) (isBig p.family)

def execute (p : Program) := plan (machine p) start (.primitive p.index) (.object 1)
def copied (p : Program) (k : Nat) := input p.final k p.replacement 0 p.initial.length

def selection (p : Program) : Bool :=
  match execute p with
  | some (.normal (.copy n k v),t) =>
    decide (n = p.initial.length ∧ v = p.replacement ∧ t = p.post) &&
    (p.family.elements true).all fun e => decide (normalize e (copied p k) = some p.result)
  | _ => false

def verify (p : Program) :=
  decide (p.family ≠ .all ∧ p.final = image p.initial [p.edit] ∧
    write p start = some (.normal (),p.post)) &&
    TypedSetStore.admitted p.family p.initial [p.edit] && selection p

variable {p : Program}
theorem verifiedParts (ok : verify p = true) :
    ((p.family ≠ .all ∧ p.final = image p.initial [p.edit] ∧
      write p start = some (.normal (),p.post)) ∧
      TypedSetStore.admitted p.family p.initial [p.edit] = true) ∧ selection p = true := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok

theorem invoked (put : write p start = some (.normal (),p.post)) :
    (coerce p).call start (.object 2) (.object 1) [] =
      some (.normal (.primitive p.replacement),p.post) := by
  change Outcome.after (write p start) _ = _
  rw [put];rfl

structure Selected (p : Program) (k : Nat) : Prop where
  converted : Checked (machine p) start (.primitive p.index) (.object 1)
    (.normal (.copy p.initial.length k p.replacement),p.post)
  output : ∀ e ∈ p.family.elements true, normalize e (copied p k) = some p.result

theorem selected (ok : selection p = true) : ∃ k, Selected p k := by
  unfold selection at ok
  cases eq : execute p with
  | none => rw [eq] at ok;cases ok
  | some a =>
    rw [eq] at ok
    obtain ⟨result,last⟩ := a
    cases result with
    | typeError | throwValue _ => cases ok
    | normal step =>
      cases step with
      | range => cases ok
      | copy n k v =>
        obtain ⟨data,run⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨rflv,rfln,rflt⟩ := of_decide_eq_true data
        subst n v last
        exact ⟨k,TypedArrays.Replacement.checked_iff.mp eq,fun e seen => of_decide_eq_true ((checked_all _ _).mp run e seen)⟩
end JsProof.Test262.TypedWithEdit
