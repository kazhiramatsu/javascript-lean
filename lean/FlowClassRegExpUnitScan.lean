import FlowClassRegExpRequest
import ObjectRegExpUnitDispatch

/-! Scan single UTF-16 units. The supplied test is only evaluated
    when the initial index has been reached. Apply the sticky check to
    the first eligible offset, without restarting the search. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SingleUnit
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpUnit (Ops Position Answer)
open PatternActions (Methods Models)
variable {S Q R W : Type} {sys : System (Heap S) Q R} {vm : System W Q R}
variable {m : Methods S Q R} {ops : Ops S}

def scan (test : Nat → Bool) (n : Nat) : Text → Plan W Q R Position
  | [] => .done none
  | u :: xs => .read fun _ =>
    if n = 0 ∧ test u = true then .done (some (0,u))
    else (scan test (n-1) xs).bind fun p => .done (p.map (fun x => (x.1+1,x.2)))

theorem scan_iff (test n s) :
    Implements vm (scan test n s) (fun w => some (RegExpUnit.scan test n s,w)) := by
  induction s generalizing n with
  | nil => exact Implements.done _
  | cons u xs ih =>
    intro w result t
    rw [scan,Runs.read_iff,RegExpUnit.scan]
    by_cases hit : n = 0 ∧ test u = true
    · rw [ite_eq_left hit,ite_eq_left hit];exact Implements.done _
    rw [ite_eq_right hit,ite_eq_right hit,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ran,last⟩
      cases (ih _).mp ran
      cases last
      rfl
    intro eq
    cases eq
    exact ⟨_,_,(ih _).mpr rfl,.done⟩

def choose (p : RegExpUnit.Code) (s : Text) (n : Number) : Plan W Q R Position :=
  (scan p.atom.accept (p.start n) s).bind fun found =>
    .done (found.bind fun x => if p.sticky && decide (x.1 ≠ p.start n) then none else some x)

theorem choose_iff (p s n) :
    Implements vm (choose p s n) (fun w => some (p.seek s n,w)) := by
  intro w out t
  rw [choose,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,scanRun,done⟩
    cases (scan_iff ..).mp scanRun
    cases done
    rfl
  intro eq
  cases eq
  exact ⟨_,_,(scan_iff ..).mpr rfl,.done⟩

theorem selected {p : RegExpUnit.Code} {s n h pos t} :
    Runs vm (choose p s n) h pos t ↔ p.Selected s n pos ∧ h = t := by
  rw [choose_iff,Option.some.injEq,Prod.mk.injEq,RegExpUnit.seek_iff]

end JsProof.Flow.SingleUnit
