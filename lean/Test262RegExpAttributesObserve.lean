import Test262RegExpAttributesDefine

/-! The actual objects from conversion and dynamic exec remain live.
A comparison against a captured binding reads the expected identity
only after the method has completed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAttributes
open Objects
open Values (Text)
open StringScripts (getter)
open RegExpClosures (Frame Base Body top Request term localVar write)
open RegExpMatch (resolve Resolved resolved)
open RegExpMatchReject (put written)

def label : RegExpProtocol.Kind := .matches

def symbol (x : Frame) (ref : String) : Option Frame := do
  let _ ← localVar x.heap ref
  if resolve x.heap label.name then
    return {x with heap := write x.heap ref (.symbol label.symbol.id)}
  else none

theorem assigned (ok : symbol x ref = some y) :
    (∃ old, localVar x.heap ref = some old) ∧ Resolved x.heap label.name ∧
      localVar y.heap ref = some (.symbol label.symbol.id) := by
  obtain ⟨old,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next path => cases rest;exact ⟨⟨old,found⟩,resolved path,RegExpClosures.read_back ..⟩
  next => cases rest

def present (x : Frame) (ref : String) (expected : Text) : Bool :=
  match Base.id top x.heap (.named ref) with
  | none => false
  | some i => resolve x.heap (label.path i) &&
      StringFlags.callable x.heap (.object label.index) &&
      decide (expected = Assignments.ascii "function")

def Present (x : Frame) (ref : String) (expected : Text) :=
  ∃ i, Base.id top x.heap (.named ref) = some i ∧ Resolved x.heap (label.path i) ∧
    StringFlags.callable x.heap (.object label.index) = true ∧
      expected = Assignments.ascii "function"

theorem resolved_iff : resolve h xs = true ↔ Resolved h xs := by
  refine ⟨resolved,?_⟩
  intro path
  induction path with
  | nil => rfl
  | cons read _ ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih⟩
    rw [RegExpMatch.Lookup.check,StringMutation.read_iff.mpr read]
    exact decide_eq_true rfl

theorem present_iff : present x ref expected = true ↔ Present x ref expected := by
  constructor
  · intro ok
    unfold present at ok
    split at ok
    next => cases ok
    next i found =>
      obtain ⟨both,yes⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨path,fn⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨i,found,resolved path,fn,of_decide_eq_true yes⟩
  · rintro ⟨i,found,path,fn,eq⟩
    rw [present,found]
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨resolved_iff.mpr path,fn⟩,decide_eq_true eq⟩

def same (x : Frame) (r : Request) (ref : String) : Option Frame := do
  let i ← Base.id top x.heap (.named r.name)
  if resolve x.heap (r.path label i) then
    let (arg,h) ← term top x.heap r.input
    let (.normal v,t) ← RegExpNamed.run {x with heap := h} i arg | none
    if localVar t ref = some v then return {x with heap := t} else none
  else none

def Same (x : Frame) (r : Request) (ref : String) (y : Frame) :=
  ∃ i arg h v t, Base.id top x.heap (.named r.name) = some i ∧
    Resolved x.heap (r.path label i) ∧ term top x.heap r.input = some (arg,h) ∧
    RegExpNamed.relation {x with heap := h} i arg (.normal v,t) ∧ localVar t ref = some v ∧
    y = {x with heap := t}

theorem compared (ok : same x r ref = some y) : Same x r ref y := by
  obtain ⟨i,id,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next path =>
    obtain ⟨⟨arg,h⟩,input,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨code,t⟩,run,done⟩ := Assign.bind_some_iff.mp rest
    cases code with
    | typeError | throwValue => cases done
    | normal v =>
      dsimp only at done
      split at done
      next sameValue => cases done;exact ⟨i,arg,h,v,t,id,resolved path,input,
        RegExpNamed.sound run,sameValue,rfl⟩
      next => cases done
  next => cases rest

def source (b : Body) : RegExpClosures.Initializer :=
  .object [(Conversion.valueOfKey,.method b)]

def install (x : Frame) (ref : String) (b : Body) : Option Frame := do
  let i ← Base.id top x.heap (.named ref)
  let (v,u) ← RegExpClosures.create x (source b)
  let t ← put u.heap i RegExpExec.lastKey v
  return {u with heap := t}

def Installed (x : Frame) (ref : String) (b : Body) (y : Frame) :=
  ∃ i v u, Base.id top x.heap (.named ref) = some i ∧
    RegExpClosures.Created x (source b) v u ∧
    Objects.Set getter u.heap i RegExpExec.lastKey v (.object i) 3 (.normal true,y.heap) ∧
    y = {u with heap := y.heap}

theorem stored (ok : install x ref b = some y) : Installed x ref b y := by
  obtain ⟨i,id,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,created,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨i,v,u,id,RegExpClosures.created created,written hit,rfl⟩

end JsProof.Test262.RegExpAttributes
