import Test262DataViewResizeTrace

/-! Successful scripts return all three events in order. A failing
SameValue assertion or an unhandled abrupt result stops the run. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects Resizable

structure Schedule where
  first : Bool
  second : Bool
  last : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trace where
  first : Event
  second : Event
  last : Event

def Program.valid (p : Program) :=
  p.setup.valid && (p.first.actual.valid && (p.second.actual.valid && p.last.valid))

def Check.run (x : Check) (s : Setup) (b : Block) (r : Bool) :=
  (trial s b x.actual r).bind fun e => if equalValue e x.expected then some e else none

def run (p : Program) (r : Schedule) : Option Trace :=
  (p.first.run p.setup p.setup.block r.first).bind fun a =>
  (p.second.run p.setup a.after r.second).bind fun b =>
  (trial p.setup b.after p.last r.last).bind fun c =>
  if caught c = some (chosen p c) then some ⟨a,b,c⟩ else none

structure Passed (p : Program) (r : Schedule) (t : Trace) : Prop where
  first : Occurs p.setup p.setup.block p.first.actual r.first t.first
  checked : t.first.effect.reply = .ok p.first.expected.eval
  second : Occurs p.setup t.first.after p.second.actual r.second t.second
  checkedAgain : t.second.effect.reply = .ok p.second.expected.eval
  last : Occurs p.setup t.second.after p.last r.last t.last
  raised : caught t.last = some (chosen p t.last)

theorem check_iff {x : Check} {s : Setup} {b : Block} {r : Bool} {e : Event}
    (ok : x.actual.valid = true) : x.run s b r = some e ↔
      Occurs s b x.actual r e ∧ e.effect.reply = .ok x.expected.eval := by
  rw [Check.run,Assign.bind_some_iff]
  constructor
  · rintro ⟨event,done,reply⟩
    split at reply
    · rename_i same;cases reply
      exact ⟨(trial_iff ok).mp done,equalValue_iff.mp same⟩
    · cases reply
  · rintro ⟨seen,eq⟩
    exact ⟨e,(trial_iff ok).mpr seen,ite_eq_left (equalValue_iff.mpr eq)⟩

variable {p : Program} {r : Schedule} {t : Trace}

theorem valid_iff : p.valid = true ↔
    p.setup.valid = true ∧ p.first.actual.valid = true ∧
    p.second.actual.valid = true ∧ p.last.valid = true := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]

theorem run_iff (ok : p.valid = true) : run p r = some t ↔ Passed p r t := by
  obtain ⟨_,a,b,c⟩ := valid_iff.mp ok
  rw [run,Assign.bind_some_iff]
  constructor
  · rintro ⟨x,first,more⟩
    obtain ⟨y,second,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨z,last,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    · rename_i raised
      cases done
      obtain ⟨one,checked⟩ := (check_iff a).mp first
      obtain ⟨two,again⟩ := (check_iff b).mp second
      exact ⟨one,checked,two,again,(trial_iff c).mp last,raised⟩
    · cases done
  · intro complete
    refine ⟨t.first,(check_iff a).mpr ⟨complete.first,complete.checked⟩,?_⟩
    refine Assign.bind_some_iff.mpr ⟨t.second,
      (check_iff b).mpr ⟨complete.second,complete.checkedAgain⟩,?_⟩
    exact Assign.bind_some_iff.mpr ⟨t.last,(trial_iff c).mpr complete.last,
      ite_eq_left complete.raised⟩

theorem Passed.unique (ok : p.valid = true) (pass : Passed p r t)
    {other : Trace} (again : Passed p r other) : t = other :=
  Option.some.inj (((run_iff ok).mpr pass).symm.trans ((run_iff ok).mpr again))

theorem Passed.frame (pass : Passed p r t) {id : ObjectId} (other : id ≠ bufferId) (i : Nat) :
    t.last.after.data id i = p.setup.block.data id i :=
  (pass.last.frame other i).trans ((pass.second.frame other i).trans (pass.first.frame other i))

theorem Passed.shortened (pass : Passed p r t) (success : t.last.success = true)
    (small : p.last.size < p.setup.endByte) (agrees : p.last.call.agrees = true) :
    p.resized = .typeError ∧ t.last.after = t.last.changed ∧ t.last.after.size = p.last.size := by
  obtain ⟨bad,noWrite,size⟩ := pass.last.shrunk success small agrees
  have expected := pass.raised
  rw [caught,bad,chosen,success] at expected
  have eq : some ErrorName.typeError = some p.resized := expected
  exact ⟨(Option.some.inj eq).symm,noWrite,size⟩

end JsProof.Test262.DataViewResize
