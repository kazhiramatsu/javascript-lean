import FlowClassStringExoticTrace

/-! Replace the exact reference operation by any power engine
    agreeing on just the operand pairs bound by the parser. For ordinary
    files the assumption list is empty. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

open Objects.Compound.Power (Engine ExactAt)

def Agrees (f : Engine) (pairs : List (Nat × Nat)) :=
  ∀ x n, (x,n) ∈ pairs → ExactAt f x n

theorem head_agrees {p : Setup} {f : Engine} {x xs}
    (ok : Agrees f (operands ⟨p,x::xs⟩)) :
    row (some f) p x = row none p x ∧ Agrees f (operands ⟨p,xs⟩) := by
  cases x with
  | verify =>
    rw [row,row]
    exact ⟨rfl,ok⟩
  | same q d =>
    rw [row,row]
    cases q with
    | literal => exact ⟨engine_agrees (q := .literal _) (p := p) trivial d,ok⟩
    | powerMinus x n delta =>
      change Agrees f ((x,n) :: operands ⟨p,xs⟩) at ok
      exact ⟨engine_agrees (p := p) (q := .powerMinus x n delta) (ok x n (.head _)) d,
        fun y m mem => ok y m (.tail _ mem)⟩

theorem pointwise {p : Setup} {f : Engine} {xs}
    (ok : Agrees f (operands ⟨p,xs⟩)) :
    ∀ x, x ∈ xs → row (some f) p x = row none p x := by
  induction xs with
  | nil => intro x mem; cases mem
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := head_agrees ok
    intro x mem
    cases mem with
    | head => exact head
    | tail _ mem => exact ih tail x mem

theorem sequence_eq {A S : Type} {a b : A → Flow.Linear.Code S Unit} {xs}
    (ok : ∀ x, x ∈ xs → a x = b x) :
    Flow.Series.compile a xs = Flow.Series.compile b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y mem => ok y (.tail x mem))
    rw [Flow.Series.compile,Flow.Series.compile,ok x (.head xs)]
    exact congrArg (fun suffix => (b x).bind fun _ => suffix) tail

theorem engine_iff {p : Program} {f : Engine} (ok : Agrees f (operands p)) :
    File (some f) p ↔ File none p := by
  rw [file_iff,file_iff,Trace,Trace,sequence_eq (pointwise (p := p.setup) (xs := p.tests) ok)]

def Complete (helpers : Bool) (p : Program) : Prop :=
  p.tests.any helper = helpers ∧ p.tests.isEmpty = false ∧ File none p

theorem complete_iff {helpers p} : Complete helpers p ↔ Verified helpers p := by
  constructor
  · rintro ⟨used,nonempty,ran⟩
    obtain ⟨made,stored,trace⟩ := file_iff.mp ran
    exact ⟨used,nonempty,made,stored,((trace_iff made stored).mp trace).1⟩
  rintro ⟨used,nonempty,made,stored,tested⟩
  exact ⟨used,nonempty,file_iff.mpr ⟨made,stored,(trace_iff made stored).mpr ⟨tested,rfl⟩⟩⟩

def Pass (helpers : Bool) (powers : List (Nat × Nat)) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ operands p = powers ∧ Complete helpers p

theorem pass_iff {helpers powers strict effective} :
    Pass helpers powers strict effective ↔ StringExotic.Pass helpers powers strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,e,w⟩ => ⟨a,b,ts,p,l,r,e,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,e,w⟩ => ⟨a,b,ts,p,l,r,e,complete_iff.mpr w⟩⟩

theorem concrete {helpers powers strict effective f}
    (checked : Pass helpers powers strict effective) (ok : Agrees f powers) :
    ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
      parse ts = some p ∧ operands p = powers ∧ File (some f) p := by
  obtain ⟨a,b,ts,p,l,r,rfl,done⟩ := checked
  exact ⟨a,b,ts,p,l,r,rfl,(engine_iff ok).mpr done.2.2⟩

end JsProof.Test262.StringExotic.ExoticFlow
