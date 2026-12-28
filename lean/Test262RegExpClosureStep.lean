import Test262RegExpClosureDispatch

/-! Script effects and their witnesses. Every symbolic method access
is resolved on the current receiver or through the original prototype.
Only the named captured bindings can be read or reassigned. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open Values (Datum)
open StringScripts (World getter)
open RegExpMatch (resolve Resolved resolved)
open RegExpProtocol (Expected inspect Observed observed)
open RegExpMatchReject (put written)

abbrev Runner := Frame → ObjectId → Objects.Value → Option Reply
abbrev Semantics := Frame → ObjectId → Objects.Value → Reply → Prop

def Sound (run : Runner) (spec : Semantics) :=
  ∀ {x i arg out}, run x i arg = some out → spec x i arg out

structure Request where
  name : String
  borrowed : Bool
  input : Term
  deriving Lean.ToExpr

def Request.path (k : RegExpProtocol.Kind) (r : Request) (i : ObjectId) :=
  if r.borrowed then k.loan else k.path i

inductive Observation where
  | result (e : Expected)
  | save (name : String)
  deriving Lean.ToExpr

def check : Observation → Reply → Option World
  | .result e,out => inspect e out
  | .save name,(.normal v,h) => do
    let _ ← localVar h name
    return write h name v
  | .save _,_ => none

inductive Checked : Observation → Reply → World → Prop where
  | asserted : Observed e out h → Checked (.result e) out h
  | saved : localVar h name = some old → localVar (write h name v) name = some v →
      Checked (.save name) (.normal v,h) (write h name v)

theorem checked (ok : check goal out = some t) : Checked goal out t := by
  unfold check at ok
  split at ok
  · exact .asserted (observed ok)
  · obtain ⟨old,prior,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .saved prior (read_back _ _ _)
  · cases ok

def apply (k : RegExpProtocol.Kind) (run : Runner) (x : Frame) (r : Request) (goal : Observation) :
    Option Frame := do
  let i ← Base.id top x.heap (.named r.name)
  if resolve x.heap (r.path k i) then
    let (arg,h) ← term top x.heap r.input
    let out ← run {x with heap := h} i arg
    return {x with heap := ← check goal out}
  else none

def Applied (k : RegExpProtocol.Kind) (spec : Semantics) (x : Frame) (r : Request) (goal : Observation)
    (y : Frame) :=
  ∃ i arg h out t, Base.id top x.heap (.named r.name) = some i ∧
    Resolved x.heap (r.path k i) ∧ term top x.heap r.input = some (arg,h) ∧
    spec {x with heap := h} i arg out ∧ Checked goal out t ∧ y = {x with heap := t}

theorem applied (sound : Sound run spec) (ok : apply k run x r goal = some y) :
    Applied k spec x r goal y := by
  obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next path =>
    obtain ⟨⟨arg,h⟩,input,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨i,arg,h,out,t,ref,resolved path,input,sound ran,checked hit,rfl⟩
  next => cases rest

def declare (x : Frame) (name : String) (init : Initializer) : Option Frame := do
  if (x.heap.extra.binding name).isNone then
    let (v,t) ← create x init
    return {t with heap := write t.heap name v}
  else none

theorem declared (ok : declare x name init = some y) :
    ∃ v t, (x.heap.extra.binding name).isNone = true ∧ Created x init v t ∧
      y = {t with heap := write t.heap name v} ∧ localVar y.heap name = some v := by
  unfold declare at ok
  split at ok
  next fresh =>
    obtain ⟨⟨v,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact ⟨v,t,fresh,created made,rfl,read_back _ _ _⟩
  next => cases ok

def replace (x : Frame) (name : String) (b : Body) : Option Frame := do
  let i ← Base.id top x.heap (.named name)
  let (fn,t) := x.allocate b
  let h ← put t.heap i RegExpExec.execKey (.object fn)
  return {t with heap := h}

theorem replaced (ok : replace x name b = some y) :
    ∃ i fn t, Base.id top x.heap (.named name) = some i ∧ x.allocate b = (fn,t) ∧
      Objects.Set getter t.heap i RegExpExec.execKey (.object fn) (.object i) 3
        (.normal true,y.heap) ∧ y.method fn = some b := by
  obtain ⟨i,id,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  obtain ⟨h,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨i,_,_,id,rfl,written set,(allocated x b).2.2⟩

end JsProof.Test262.RegExpClosures
