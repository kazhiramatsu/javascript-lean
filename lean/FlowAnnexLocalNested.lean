import FlowAnnexLocalCell
import Test262AnnexLocalNested

/-!
A second lexical declaration shadows the first. The control case
omits the intervening lexical name from the publication check. The
same two allocations and call algorithm then pick a different body.
A read inside try records a ReferenceError only for a missing cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexLocal (Capture outer)
open AnnexBarrierComposition (instantiate instantiate_eq execute execute_eq)
open AnnexEvalComposition (get get_eq invoke invoke_eq)

def first : State := {locals := {main := some .undef}}

def copied (s : State) (n : Nat) : State :=
  let (i,t) := AnnexEval.allocate s (.number n)
  {t with locals := {main := some (.object i)}}

def outerState (a : Nat) := copied first a
def innerState (a b : Nat) := (AnnexEval.allocate (outerState a) (.number b)).2

def nested (publishInner : Bool) (a b : Nat) : Code State (List V) :=
  (instantiate .caller [] .block).bind fun _ =>
    (execute .caller [] (outer a) .undef).bind fun _ =>
      (execute .caller (if publishInner then [] else [.block .f]) (outer b) .undef).bind fun _ =>
        (get .caller .f).bind fun f => (invoke f).bind fun v => .done [v]

theorem nested_eq (a b : Nat) :
    effect (nested false a b) {} = some ([num a],innerState a b) := by
  have left : AnnexBarrier.enterBlock .caller [] (outer a) first = some (outerState a) := rfl
  have right : AnnexBarrier.enterBlock .caller [.block .f] (outer b) (outerState a) =
      some (innerState a b) := rfl
  have found := AnnexLocal.shadows a b first (AnnexBarrier.enter_iff.mp left)
    (AnnexBarrier.enter_iff.mp right)
  have setup : store (instantiate .caller [] .block) {} = some first :=
    (instantiate_eq ..).trans rfl
  rw [nested,proceed setup,proceed ((execute_eq ..).trans left),ite_eq_right (by decide),
    proceed ((execute_eq ..).trans right),sequence,get_eq,found.1]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,invoke_eq,found.2.1]
  rfl

theorem overwrite_eq (a b : Nat) :
    effect (nested true a b) {} = some ([num b],copied (outerState a) b) := by
  have left : AnnexBarrier.enterBlock .caller [] (outer a) first = some (outerState a) := rfl
  have right : AnnexBarrier.enterBlock .caller [] (outer b) (outerState a) =
      some (copied (outerState a) b) := rfl
  have found := AnnexBarrier.enter_iff.mp right
  have setup : store (instantiate .caller [] .block) {} = some first :=
    (instantiate_eq ..).trans rfl
  rw [nested,proceed setup,proceed ((execute_eq ..).trans left),ite_eq_left rfl,
    proceed ((execute_eq ..).trans right),sequence,get_eq,found.published (fun _ h => nomatch h)]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,invoke_eq,found.call]
  rfl

def attempt : Code State Capture :=
  .read fun s => match s.locals.read .f with
  | some _ => .done .untouched
  | none => .done .referenceError

theorem attempt_eq (s : State) : effect attempt s = some (AnnexLocal.attempt s,s) := by
  rw [attempt,effect,AnnexLocal.attempt,AnnexEval.get]
  cases s.locals.read .f <;> rfl

def guarded (f : Form) : Code State (List V) :=
  (instantiate .caller [] f).bind fun _ =>
    attempt.bind fun first =>
      (execute .caller [] ⟨f,.undef⟩ .undef).bind fun _ =>
        attempt.bind fun last =>
          Flow.Linear.require (first = .untouched ∧ last = .untouched) (.done [.undef,.undef])

theorem guarded_eq (f : Form) :
    ∃ s t, effect (guarded f) {} = some ([.undef,.undef],t) ∧
      Trace (instantiate .caller [] f) {} () s ∧
      Trace (get .caller .f) s .undef s ∧
      Trace (execute .caller [] ⟨f,.undef⟩ .undef) s () t ∧
      Trace (get .caller .f) t (AnnexEval.enter s .undef).localF t := by
  obtain ⟨s,t,setup,pre,act,post,left,right,_⟩ := AnnexLocal.readback f
  have before := (instantiate_eq ..).trans setup
  have block := (execute_eq _ _ _ .undef _).trans act
  refine ⟨s,t,?_,store_trace.mpr before,?_,store_trace.mpr block,?_⟩
  · rw [guarded,proceed before,next (attempt_eq ..),proceed block,next (attempt_eq ..),
      left,right];rfl
  · rw [Trace,trace_iff,get_eq,pre];rfl
  · rw [Trace,trace_iff,get_eq,post];rfl

end JsProof.Test262.AnnexLocalComposition
