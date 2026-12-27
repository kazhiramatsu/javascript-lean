import Test262TypedArrayBigStep

/-! The checker runs once per concrete content codec. The soundness
proof quantifies over both byte orders, all mutable factories and
the entire ordinary heap. The input bytes are prepared by the same
construction relation as read-only typed array observations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBigConversion
open Objects TypedArrays
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedArrayUpdate (Image Mirrors Preserves)

def run (k : Element) : Image → List Op → Option Image
  | a,[] => some a
  | a,op :: ops => do run k (← step k a op) ops

inductive Trace {S : Type} (c : Layout) : State S → List Op → State S → Prop where
  | done : Trace c s [] s
  | next : Transition c s op t → Trace c t rest u → Trace c s (op :: rest) u

variable {S : Type} {a b : Image} {c : Layout} {s t : State S}

theorem trace (big : TypedArrayWrite.isBig c.view.element = true)
    (original : Mirrors a c s) (ok : run c.view.element a ops = some b) :
    ∃ t, Trace c s ops t ∧ Mirrors b c t := by
  induction ops generalizing a s with
  | nil => cases ok;exact ⟨s,.done,original⟩
  | cons _ _ ih =>
    obtain ⟨_,now,later⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,effect,mirror⟩ := stepped big original now
    obtain ⟨_,actions,last⟩ := ih mirror later
    exact ⟨_,.next effect actions,last⟩

theorem Trace.preserves (history : Trace c s rows t) : Preserves c s t := by
  induction history with
  | done => exact .refl
  | next step _ later => exact step.preserves.trans later

structure Program where
  cells : List Values.Datum
  ops : List Op
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : TypedArrayIndex.Sample := ⟨.big,true,false,false,p.cells⟩

def check (p : Program) := p.sample.check && (Family.big.elements true).all
  fun k => (run k (TypedArrayUpdate.image p.sample) p.ops).isSome

def Visit (p : Program) (f : Factory) (little : Bool) (k : Element) :=
  ∃ mem, TypedArrayIndex.Prepared p.sample k f little mem ∧
    let a := p.sample.snapshot k f little mem
    ∀ (S : Type) (h : Heap S), ∃ t, Trace (fromView a) (fromHeap a h) p.ops t ∧
      Preserves (fromView a) (fromHeap a h) t

def Verified (p : Program) :=
  ∀ (flags : Features) (little : Bool) (f : Factory),
    f ∈ TypedArraySetup.factories .mutable flags → Visits (Visit p f little) TypedArrayFamily.bigints

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Values.checked_all] at ok
  intro flags little f selected
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have allowed := ((Family.big.admitted k true).mp member).1
  obtain ⟨mem,built⟩ := TypedArrayIndex.prepared (flags := flags) (half := true) ok.1 member selected little
  obtain ⟨_,finished⟩ := TypedArrayUpdate.present (ok.2 k member)
  refine ⟨mem,built,?_⟩
  intro view S h
  have mirror := TypedArrayUpdate.prepared built (by intro bad;cases bad) allowed h
  have big : TypedArrayWrite.isBig k = true :=
    (TypedArrayUpdate.agrees (family := .big) (by intro bad;cases bad) allowed).symm
  obtain ⟨t,history,_⟩ := trace big mirror finished
  exact ⟨t,history,history.preserves⟩

end JsProof.Test262.TypedArrayBigConversion
