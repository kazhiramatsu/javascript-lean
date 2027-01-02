import FlowResizeLengthAmount

/-! Evaluate a property before computing its expected count. Keep the
exact final heap for every fallback implementation. Determinism of
the arithmetic plan makes the expected number common to all calls. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Shape View Check Body Amount Round Example)
open Objects.TypedArrays (Element)
open TypedArrayBrands (number)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (projection Visits visits_iff)
open Flow.Linear (Code machine effect require require_iff fetch ask ask_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {s : Shape} {v : View} {n w k offset maximum : Nat}
  {saved : Option Nat} {a : Amount} {off enabled : Bool} {body : Body}
  {q : Check} {xs : List Check} {rs : List Round}
open TypedRABLength (Holds)
open Objects (Heap Calls)
open TypedStorage (getter returned_iff)
open TypedArrayInstances (Getter)
open GeneratorMeta (V)
variable {fn : Calls Unit} {h t : Heap Unit}

def check (s : Shape) (e : Element) (n offset : Nat) (saved : Option Nat)
    (q : Check) (fn : Calls Unit) : Code (Heap Unit) Unit :=
  (getter (s.layout e) (.live n) q.getter fn).bind fun out =>
    ask (amount e.bytes offset saved q.expected) fun k =>
      require (out = .normal (number k)) (.done ())

theorem check_iff :
    Trace (check s e n offset saved q fn) h () t ↔
      ∃ k, q.expected.eval e.bytes offset saved = some k ∧
        Trace (getter (s.layout e) (.live n) q.getter fn) h (.normal (number k)) t := by
  rw [Trace,Flow.VM.execution_iff,check,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,ran,rest⟩
    obtain ⟨k,seen,accepted⟩ := ask_iff.mp rest
    obtain ⟨rfl,done⟩ := require_iff.mp accepted
    cases done
    exact ⟨k,amount_iff.mp seen,Flow.VM.execution_iff.mpr ran⟩
  · rintro ⟨k,seen,ran⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp ran,ask_iff.mpr
      ⟨k,amount_iff.mpr seen,require_iff.mpr ⟨rfl,.done⟩⟩⟩

def inert : Calls Unit := fun _ _ _ x => (.typeError,x)

def Observed (s : Shape) (e : Element) (n offset : Nat) (saved : Option Nat) (q : Check) :=
  let realm := projection e .prototype q.getter.key
  ∀ fn, Trace (check s e n offset saved q fn) realm () realm

theorem observed_iff : Observed s e n offset saved q ↔ Holds s e n offset saved q := by
  constructor
  · intro all
    obtain ⟨k,eval,_⟩ := check_iff.mp (all inert)
    refine ⟨k,eval,returned_iff.mp ?_⟩
    intro fn
    obtain ⟨j,eq,ran⟩ := check_iff.mp (all fn)
    cases Option.some.inj (eq.symm.trans eval)
    exact ran
  · rintro ⟨k,evaluation,ran⟩ fn
    exact check_iff.mpr ⟨k,evaluation,returned_iff.mpr ran fn⟩

end JsProof.Test262.ResizeLength
