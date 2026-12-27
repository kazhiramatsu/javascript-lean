import Test262DynamicArgumentEval

/-!
Restricted synchronous generator and helper contexts. An initial next suspends inside the specifier, a second supplies the value of yield and returns the new import promise. No host request occurs on first suspension. Helpers use a captured binding, or new.target pointing at the invoked constructor with its own toString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values

inductive Pending where
  | ready (value : Operand)
  | wait (text : Text)
  deriving Repr

inductive Frame where
  | start (yielded : Option Nat)
  | suspended
  | complete
  deriving Repr

inductive Result where
  | pause (value : Datum)
  | request (v : Text)
  | closed
  deriving Repr

def sentValue : Option Nat → Datum
  | none => .undef
  | some n => .number (Number.ofNat n)

def next (arg : Text) : Frame → Result × Frame
  | .start yielded => (.pause (sentValue yielded),.suspended)
  | .suspended => (.request arg,.complete)
  | .complete => (.closed,.complete)

theorem suspend_then_request (yielded : Option Nat) (first second third : Text) :
    next first (.start yielded) = (.pause (sentValue yielded),.suspended) ∧
    next second .suspended = (.request second,.complete) ∧
    next third .complete = (.closed,.complete) := ⟨rfl,rfl,rfl⟩

def checkedYield (expected : Option Nat) (actual : Datum) : Bool :=
  match expected with
  | none => true
  | some n => Harness.same actual (.number (Number.ofNat n))

def Resume.run (s : State) (g : Resume) : Option (Pending × State) := do
  guard (if g.declares then s.iterator.isNone else decide (s.iterator = some g.iter))
  let some ⟨_,.generator yielded⟩ := s.find g.factory | none
  let (.pause x,frame) := next [] (.start yielded) | none
  guard (checkedYield g.expected x)
  let arg ← s.text g.arg
  let (.request operand,.complete) := next arg frame | none
  return (.ready (.text operand),{s with iterator := some g.iter})

def Query.prepare (s : State) (strict : Bool) : Query → Option (Pending × State)
  | .direct e => do
    let (value,after) ← e.eval s strict
    return (.ready value,after)
  | .awaitText x => do return (.wait (← s.text x),s)
  | .forward fn => do
    let some ⟨_,.importer operand⟩ := s.find fn | none
    return (.ready (.text (← s.text operand)),s)
  | .construct fn => do
    let some ⟨_,.constructor body⟩ := s.find fn | none
    return (.ready (.object .function (some body)),s)
  | .resume g => g.run s

theorem resumed {s : State} {g : Resume} {result : Pending} {after : State}
    (ok : g.run s = some (result,after)) :
    ∃ w sent text, s.find g.factory = some ⟨w,.generator sent⟩ ∧
      (∀ n, g.expected = some n → sentValue sent = .number (Number.ofNat n)) ∧
      s.text g.arg = some text ∧ result = .ready (.text text) ∧
      after = {s with iterator := some g.iter} := by
  unfold Resume.run at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases found : s.find g.factory with
  | none => rw [found] at ok; cases ok
  | some cell =>
    rw [found] at ok
    obtain ⟨w,value⟩ := cell
    cases value with
    | generator sent =>
      change (guard (checkedYield g.expected (sentValue sent) = true) >>= _) = _ at ok
      obtain ⟨_,accept,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨text,got,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases ok
      refine ⟨w,sent,text,rfl,?_,got,rfl,rfl⟩
      intro n compared
      have equal := guard_ok accept
      rw [compared] at equal
      exact (Harness.same_iff _ _).mp equal
    | _ => cases ok

theorem post_store {s t strict place concat rhs text}
    (ok : Place.evaluate s strict place concat rhs = some (text,t)) :
    Query.prepare s strict (.direct (.assign place concat rhs)) = some (.ready (.text text),t) := by
  rw [Query.prepare,assigned_argument ok]
  rfl

theorem inner_wait {s : State} {x v} (h : s.text x = some v) (strict : Bool) :
    Query.prepare s strict (.awaitText x) = some (.wait v,s) := by
  rw [Query.prepare,h]; rfl

end JsProof.Test262.DynamicArgument
