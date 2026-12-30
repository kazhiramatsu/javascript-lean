import Test262RegExpLiveCursorCall

/-! Result capture writes the Script binding before the assertion.
Uncaptured calls assert the live lastIndex on the same receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpExecArguments (read saw Saw)

inductive Goal where
  | present (yes : Bool)
  | equal (s : Text)
  | index (n : Nat)
  deriving Lean.ToExpr

structure Row where
  pattern : Text
  body : Body
  subject : Text
  method : Method
  goal : Goal
  deriving Lean.ToExpr

def result (name : String) (v : Objects.Value) : Lookup := ⟨globalId,key name,v⟩

def save (name : String) (v : Objects.Value) (h : World) : Option World := do
  let t ← place h name v
  if (result name v).check t then some t else none

def Saved (name : String) (v : Objects.Value) (h t : World) :=
  Placed h name v t ∧ (result name v).Read t

theorem saved (ok : save name v h = some t) : Saved name v h t := by
  unfold save at ok
  obtain ⟨_,put,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next hit => cases tail; exact ⟨placed put,Lookup.read hit⟩
  next => cases tail

def observe (n : Names) (i : ObjectId) (v : Objects.Value) (h : World) : Goal → Option World
  | .present b => if decide (v ≠ .primitive .null) = b then save n.result v h else none
  | .equal s => if v = text s then save n.result v h else none
  | .index k =>
    if (RegExpBirth.lookup n.receiver i).check h && read h i lastKey (.number (.ofNat k))
    then some h else none

inductive Observed (n : Names) (i : ObjectId) (v : Objects.Value) (h : World) : Goal → World → Prop
  | present : Saved n.result v h t → decide (v ≠ .primitive .null) = b →
      Observed n i v h (.present b) t
  | equal : Saved n.result v h t → v = text s → Observed n i v h (.equal s) t
  | index : (RegExpBirth.lookup n.receiver i).Read h → Saw h i lastKey (.number (.ofNat k)) →
      Observed n i v h (.index k) h

theorem observed (ok : observe n i v h g = some t) : Observed n i v h g t := by
  cases g with
  | present =>
    rw [observe] at ok
    split at ok
    next eq => exact .present (saved ok) eq
    next => cases ok
  | equal =>
    rw [observe] at ok
    split at ok
    next eq => exact .equal (saved ok) eq
    next => cases ok
  | index =>
    rw [observe] at ok
    split at ok
    next yes =>
      cases ok
      obtain ⟨bound,seen⟩ := Bool.and_eq_true_iff.mp yes
      exact .index (Lookup.read bound) (saw seen)
    next => cases ok

def row (n : Names) (r : Row) (f : Text) (h : World) : Option World := do
  let (i,m) ← construct n.receiver r.pattern f h
  let (x,a) ← install n.receiver i r.body m
  let (.normal v,u) ← execute x a r.subject r.method | none
  observe n i v u r.goal

def Evaluated (n : Names) (r : Row) (f : Text) (h t : World) :=
  ∃ i m x a v u, Constructed n.receiver r.pattern f h i m ∧
    Installed n.receiver i r.body m x a ∧ Executed x a r.subject r.method (.normal v,u) ∧
    Observed n i v u r.goal t

theorem evaluated (ok : row n r f h = some t) : Evaluated n r f h t := by
  unfold row at ok
  obtain ⟨⟨i,m⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,a⟩,installedHook,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,call,seen⟩ := Assign.bind_some_iff.mp rest
  split at seen
  next => exact ⟨i,m,x,a,_,_,constructed made,installed installedHook,executed call,observed seen⟩
  next => cases seen

def iteration (n : Names) (r : Row) (v : Objects.Value) (h : World) : Option World := do
  let .primitive (.text f) := v | none
  let t ← place h n.flag v
  if (result n.flag v).check t then row n r f t else none

def IterationStep (n : Names) (r : Row) (v : Objects.Value) (h t : World) :=
  ∃ f u, v = text f ∧ Placed h n.flag v u ∧ (result n.flag v).Read u ∧ Evaluated n r f u t

theorem iterationStep (ok : iteration n r v h = some t) : IterationStep n r v h t := by
  unfold iteration at ok
  split at ok
  next f =>
    obtain ⟨u,put,body⟩ := Assign.bind_some_iff.mp ok
    split at body
    next seen => exact ⟨f,u,rfl,placed put,Lookup.read seen,evaluated body⟩
    next => cases body
  next => cases ok

end JsProof.Test262.RegExpLiveCursor
