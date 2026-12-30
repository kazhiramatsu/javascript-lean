import ObjectDateForbiddenYear
import Test262DateNumberCoercion
import ObjectIteratorIndexedDrain
import Test262Assert

/-! The immutable array contains only strings. Iterator and Date
allocations are disjoint. Only the resulting primitives cross over.
Both entry points consume exactly the same Date parsing decision. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.DateYearZero
open Objects Objects.Dates DateDisplayRealm
open DateNumberCoercion (Active W Converted)
open Values (Text Number)
open Iteration
open GeneratorMeta (V key)

inductive Mode where
  | parse
  | construct
  deriving Lean.ToExpr

structure Program where
  inputs : List Text
  mode : Mode
  nan : Bool
  deriving Lean.ToExpr

def elements (ss : List Text) : List V := ss.map fun s => .primitive (.text s)
def literal (ss : List Text) := Arrays.build (some 1) ss.length ((elements ss).map some)
def source (ss : List Text) : Indexed.World Unit :=
  Indexed.start ⟨[{},Arrays.build (some 0) 0 [],literal ss],()⟩ 2 .value

def ops : Indexed.Ops Unit := Indexed.plain ⟨0,1⟩
def enumerated (ss : List Text) : Bool :=
  match Indexed.collect ops 9 (source ss) with
  | none => false
  | some (vs,_) => decide (vs = elements ss)

def Enumerated (ss : List Text) :=
  Arrays.literal (some 1) ((elements ss).map some) = some (literal ss) ∧
  ∃ t, Indexed.Collected ops (source ss) (elements ss) t

theorem enumeration {ss} (ok : enumerated ss = true) : Enumerated ss := by
  unfold enumerated at ok
  cases result : Indexed.collect ops 9 (source ss) with
  | none => rw [result] at ok;cases ok
  | some out =>
    obtain ⟨vs,t⟩ := out
    rw [result] at ok
    have same : vs = elements ss := of_decide_eq_true ok
    subst vs
    obtain ⟨done,small⟩ := Indexed.collected result
    refine ⟨?_,t,done⟩
    rw [elements,List.length_map] at small
    have bound : ss.length ≤ Arrays.maxLength :=
      Nat.le_trans (Nat.le_of_lt small) (by decide)
    unfold Arrays.literal literal elements
    simp only [List.length_map,ite_eq_left bound]

def expected (nan : Bool) : Number := if nan then .nan else .posZero
def check (p : Program) := enumerated p.inputs &&
  (p.inputs.all fun s => (ForbiddenYear.parse s).isSome) &&
    Harness.same (.number .nan) (.number (expected p.nan))

inductive Evaluated : Mode → W → Text → W → Prop where
  | parse : IntrinsicOwn.Reads w.heap 0 (key "parse") (.object 23) →
      realm.calls 23 = true → ForbiddenYear.Rejected s → Evaluated .parse w s w
  | construct : ForbiddenYear.Rejected s → TimeClip.Clips .nan .invalid →
      DateRealm.Created realm w .invalid i t →
      Converted t i .invalid → Evaluated .construct w s t

inductive Runs (mode : Mode) (nan : Bool) : W → List Text → W → Prop where
  | stop : Runs mode nan w [] w
  | step : Evaluated mode w s t → Harness.same (.number .nan) (.number (expected nan)) = true →
      Runs mode nan t tail u → Runs mode nan w (s::tail) u

theorem evaluated {w s} (pre : Active w) (ok : (ForbiddenYear.parse s).isSome = true)
    (mode : Mode) : ∃ t, Evaluated mode w s t ∧ Active t := by
  cases answer : ForbiddenYear.parse s with
  | none => rw [answer] at ok;cases ok
  | some e =>
    have rejected := (ForbiddenYear.parse_iff.mp answer).1
    cases mode with
    | parse => exact ⟨_,.parse (IntrinsicOwn.HasSlot.read pre.dates.parse) rfl rejected,pre⟩
    | construct =>
      obtain ⟨_,_,made⟩ := DateRealm.create pre.dates.base (e := .invalid) trivial
      have next := pre.keep made.extendsOld
      exact ⟨_,.construct rejected (TimeClip.clips .nan) made
        (DateNumberCoercion.converted next made.holds),next⟩

theorem run {w ss nan} (pre : Active w) (mode : Mode)
    (ok : ss.all (fun s => (ForbiddenYear.parse s).isSome) = true)
    (observed : Harness.same (.number .nan) (.number (expected nan)) = true) :
    ∃ t, Runs mode nan w ss t := by
  induction ss generalizing w with
  | nil => exact ⟨_,.stop⟩
  | cons s rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,seen,next⟩ := evaluated pre ok.1 mode
    obtain ⟨_,tail⟩ := ih next ok.2
    exact ⟨_,.step seen observed tail⟩

def Verified (p : Program) :=
  Enumerated p.inputs ∧ ∃ t, Runs p.mode p.nan initial p.inputs t

theorem verified {p} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨enumeration ok.1.1,run DateNumberCoercion.active _ ok.1.2 ok.2⟩

end JsProof.Test262.DateYearZero
