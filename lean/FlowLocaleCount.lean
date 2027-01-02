import FlowClassJoinRun

/-! Count each attempt to convert an element, including a final one
that throws. A failed append or an exhausted budget yields no trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.LocaleSchedule
open Objects (Heap)
open Values (Text)
open Objects.ArrayJoin (Visits)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {h t : Heap S} {acc sep : Text} {out : Objects.Completion Text}
  {p : Objects.ArrayJoin.Plan} {k work fuel : Nat}
open JoinSchedule (Methods Models advance advance_iff)
variable {m : Methods S Q R} {ops : Objects.ArrayJoin.Ops S}

abbrev Counted (S Q R : Type) := Plan (Heap S) Q R (Objects.Completion Text × Nat)

def tick (x : Counted S Q R) : Counted S Q R :=
  x.bind fun r => .done (r.1,r.2+1)

theorem tick_iff {x : Counted S Q R} :
    Runs sys (tick x) h (out,work) t ↔
      ∃ n, Runs sys x h (out,n) t ∧ work = n+1 := by
  rw [tick,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,n⟩,_,run,stop⟩; cases stop; exact ⟨n,run,rfl⟩
  · rintro ⟨n,run,rfl⟩; exact ⟨_,_,run,.done⟩

def scan (m : Methods S Q R) (p : Objects.ArrayJoin.Plan) (k : Nat) (acc : Text) :
    Nat → Counted S Q R
  | 0 => if k < p.length then .blocked "insufficient length" else .done (.normal acc,0)
  | fuel+1 => if k < p.length then
      (advance m p k acc).bind fun
        | .normal text => tick (scan m p (k+1) text fuel)
        | .typeError => .done (.typeError,1)
        | .throwValue e => .done (.throwValue e,1)
    else .done (.normal acc,0)

theorem observed (ok : Models sys m ops)
    (run : Runs sys (scan m p k acc fuel) h (out,work) t) :
    Visits ops p h k acc (out,t) work := by
  induction fuel generalizing k acc h work with
  | zero =>
    rw [scan] at run
    split at run
    · cases run
    · next done => cases run; exact .done done
  | succ fuel ih =>
    rw [scan] at run
    split at run
    · next yes =>
      obtain ⟨r,u,first,next⟩ := Runs.bind_iff.mp run
      have read := (advance_iff ok p k acc).mp first
      cases r with
      | normal b =>
        obtain ⟨n,tail,rfl⟩ := tick_iff.mp next
        exact .more yes read (ih tail)
      | typeError => cases next; exact .typeError yes read
      | throwValue => cases next; exact .thrown yes read
    · next done => cases run; exact .done done

theorem realize (ok : Models sys m ops)
    (steps : Visits ops p h k acc (out,t) work) (room : work ≤ fuel) :
    Runs sys (scan m p k acc fuel) h (out,work) t := by
  generalize eq : (out,t) = result at steps
  induction steps generalizing fuel with
  | done endPos => cases eq; cases fuel <;> rw [scan,ite_eq_right endPos] <;> exact .done
  | typeError yes read | thrown yes read =>
    cases eq
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [scan,ite_eq_left yes,Runs.bind_iff]
      exact ⟨_,_,(advance_iff ok _ _ _).mpr read,.done⟩
  | more yes read _ ih =>
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [scan,ite_eq_left yes,Runs.bind_iff]
      exact ⟨_,_,(advance_iff ok _ _ _).mpr read,
        tick_iff.mpr ⟨_,ih (Nat.le_of_succ_le_succ room) eq,rfl⟩⟩

theorem scan_iff (ok : Models sys m ops) :
    Runs sys (scan m p k acc (p.length-k)) h (out,work) t ↔
      Visits ops p h k acc (out,t) work :=
  ⟨observed ok,fun v => realize ok v v.bound⟩

end JsProof.Flow.LocaleSchedule
