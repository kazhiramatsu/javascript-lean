import Test262RegExpMatchEventsOps

/-! Split at the global collector boundary, retaining the actual
allocation and the text returned by the flags getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpMatches (request allocate)
open RegExpQuery (strictWrite zero Written)
open RegExpMatchLens (step choose)

structure Start where
  subject : Text
  flags : Text
  array : Option ObjectId
  deriving Lean.ToExpr

def beginLoop (p : Header) (s : Site) (subject f : Text) (h : World) :
    Option (Start × World) :=
  if (request s.receiver subject f).global then do
    let (.normal (),t) ← strictWrite (executor p s) h s.receiver zero | none
    let (i,u) := allocate 1 t
    return (⟨subject,f,some i⟩,u)
  else some (⟨subject,f,none⟩,h)

def resume (p : Header) (s : Site) (x : Start) (h : World) :
    Option (Outcome State Objects.Value) :=
  match x.array with
  | none => RegExpUnit.expose (RegExpExec.run (executor p s) h s.receiver x.subject)
  | some i => do
    let q := request s.receiver x.subject x.flags
    let (c,y) ← PostTest.run (step (response p s) (executor p s) q i) budget ⟨h,0⟩
    return (c,y.heap)

inductive Started (p : Header) (s : Site) (subject f : Text) (h : World) :
    Start → World → Prop where
  | single : (request s.receiver subject f).global = false →
      Started p s subject f h ⟨subject,f,none⟩ h
  | many : (request s.receiver subject f).global = true →
      Written (executor p s) h s.receiver zero (.normal (),t) →
      allocate 1 t = (i,u) → Started p s subject f h ⟨subject,f,some i⟩ u

theorem started (ok : beginLoop p s subject f h = some (x,t)) :
    Started p s subject f h x t := by
  unfold beginLoop at ok
  split at ok
  next yes =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    split at b
    next _ eq =>
      cases eq
      cases b
      exact .many yes (RegExpQuery.strict_iff.mp a) rfl
    next => cases b
  next no => cases ok;exact .single (Bool.eq_false_iff.mpr no)

theorem recovers (entry : Started p s subject f h x t) :
    choose (response p s) (library p s) s.receiver subject f h = resume p s x t := by
  cases entry with
  | single no =>
    unfold choose
    dsimp only
    rw [no,ite_eq_right (by decide)]
    rfl
  | many yes write alloc =>
    unfold choose
    dsimp only
    rw [ite_eq_left yes,Outcome.after]
    change Option.bind (strictWrite (executor p s) h s.receiver zero) _ = _
    rw [RegExpQuery.strict_iff.mpr write]
    cases alloc
    rfl

def openMatch (p : Header) (s : Site) (h : World) : Option (Start × World) := do
  guard (resolve h (path p s))
  let lib := library p s
  let (.normal subject,t) ← Strings.toText lib.exec.strings h (text s.subject) | none
  let (.normal value,u) ← RegExpFlags.access lib.exec.getter lib.flagsGetter lib.exec.fuel
    t s.receiver Strings.Protocol.flags | none
  let (.normal fs,v) ← Strings.toText lib.exec.strings u value | none
  beginLoop p s subject fs v

def Opened (p : Header) (s : Site) (h : World) (x : Start) (z : World) :=
  let lib := library p s
  Resolved h (path p s) ∧ ∃ subject t value u fs v,
    Strings.toText lib.exec.strings h (text s.subject) = some (.normal subject,t) ∧
    RegExpFlags.access lib.exec.getter lib.flagsGetter lib.exec.fuel t s.receiver
      Strings.Protocol.flags = some (.normal value,u) ∧
    Strings.toText lib.exec.strings u value = some (.normal fs,v) ∧
    Started p s subject fs v x z

theorem opened (ok : openMatch p s h = some (x,z)) : Opened p s h x z := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  split at d
  next _ _ eq =>
    cases eq
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    split at f
    next _ _ eq =>
      cases eq
      obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
      split at j
      next _ _ eq =>
        cases eq
        exact ⟨resolved (GeneratorMeta.guarded a),_,_,_,_,_,_,c,e,g,started j⟩
      next => cases j
    next => cases f
  next => cases d

end JsProof.Test262.RegExpMatchEvents
