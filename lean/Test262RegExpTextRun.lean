import Test262RegExpTextDirect
import Test262RegExpTextProto

/-! Execute subsequent assertions in the heap following all earlier
observations and allocations. The optional textual operands are
resolved at each use, including after a successful match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open StringScripts (World)

def step (h : World) (r : Row) : Option World :=
  match r.query with
  | .test b => test r.source r.arg b h
  | .exec e => exec r.source r.arg e h
  | .matching e => matching r.source r.arg e h
  | .search n => find r.source r.arg n h

def Observed (h : World) (r : Row) (t : World) :=
  match r.query with
  | .test b => Tested r.source r.arg b h t
  | .exec e => Executed r.source r.arg e h t
  | .matching e => Matching r.source r.arg e h t
  | .search n => Search r.source r.arg n h t

theorem observed (ok : step h r = some t) : Observed h r t := by
  unfold step at ok
  unfold Observed
  cases q : r.query <;> rw [q] at ok
  · exact tested ok
  · exact executed ok
  · exact matched ok
  · exact searched ok

def execute (h : World) : List Row → Option World
  | [] => some h
  | r :: rs => do execute (← step h r) rs

inductive Trace : World → List Row → World → Prop
  | done : Trace h [] h
  | more : Observed h r t → Trace t rs u → Trace h (r :: rs) u

theorem traced (ok : execute h rs = some t) : Trace h rs t := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (observed one) (ih rest)

def run (p : Program) := do execute (← declare p.binding) p.body
def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ h t, Declared p.binding h ∧ Trace h p.body t

theorem verified (ok : check p = true) : Verified p := by
  cases done : run p with
  | none => rw [check,done] at ok;cases ok
  | some t =>
    obtain ⟨h,created,rest⟩ := Assign.bind_some_iff.mp done
    exact ⟨h,t,declared created,traced rest⟩

end JsProof.Test262.RegExpText
