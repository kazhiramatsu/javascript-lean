import Test262RegExpFlagHookResult

/-! All rows start with fresh ordinary RegExp receivers. The array
iterator, the captured Boolean and the previous assignments share
a single ordinary heap in both strictness modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagHook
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
open RegExpLiveCursor (Names Placed place placed result construct Constructed constructed)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpLiveCursor (loop Looped looped)

def declare (n : Names) : Option World := do
  let h ← GlobalVar.introduce globalId initial (key n.flag)
  let t ← GlobalVar.introduce globalId h (key n.receiver)
  GlobalVar.introduce globalId t (key n.result)

def Declared (n : Names) (t : World) := ∃ h u, ∀ strict,
  GlobalVar.Introduced globalId strict initial (key n.flag) h ∧
  GlobalVar.Introduced globalId strict h (key n.receiver) u ∧
  GlobalVar.Introduced globalId strict u (key n.result) t

theorem declared (ok : declare n = some t) : Declared n t := by
  unfold declare at ok
  obtain ⟨h,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,two,three⟩ := Assign.bind_some_iff.mp rest
  exact ⟨h,u,fun s => ⟨GlobalVar.introduced one s,GlobalVar.introduced two s,
    GlobalVar.introduced three s⟩⟩

def row (p : Program) (v : Objects.Value) (h : World) : Option World := do
  let .primitive (.text f) := v | none
  let a ← place h p.names.flag v
  if (result p.names.flag v).check a then
    let (i,m) ← construct p.names.receiver p.pattern f a
    let b ← place m.heap p.names.result (bool p.initialValue)
    let (x,c) ← install p.names p.hook i b
    if (result p.names.result (bool p.before)).check c then
      let u ← probe p.names.receiver x {m with heap := c} i p.input
      finish p f u
    else none
  else none

def Row (p : Program) (v : Objects.Value) (h t : World) :=
  ∃ f a i m b x c u, v = text f ∧ Placed h p.names.flag v a ∧
    (result p.names.flag v).Read a ∧ Constructed p.names.receiver p.pattern f a i m ∧
    Placed m.heap p.names.result (bool p.initialValue) b ∧ Installed p.names p.hook i b x c ∧
    (result p.names.result (bool p.before)).Read c ∧
    Probed p.names.receiver x {m with heap := c} i p.input u ∧ Finished p f u t

theorem checked (ok : row p v h = some t) : Row p v h t := by
  unfold row at ok
  split at ok
  next f =>
    obtain ⟨a,flag,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next yes =>
      obtain ⟨⟨i,m⟩,made,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨b,set,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨⟨x,c⟩,new,tail⟩ := Assign.bind_some_iff.mp tail
      dsimp only at tail
      split at tail
      next before =>
        obtain ⟨u,ran,done⟩ := Assign.bind_some_iff.mp tail
        exact ⟨f,a,i,m,b,x,c,u,rfl,placed flag,Lookup.read yes,constructed made,
          placed set,installed new,Lookup.read before,probed ran,finished done⟩
      next => cases tail
    next => cases tail
  next => cases ok

def inputs (p : Program) : List RegExpExecFallback.Atom := p.flags.map fun f => .primitive (.text f)

def run (p : Program) : Option World := do
  let h ← declare p.names
  loop (inputs p) (row p) h

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ h t, Declared p.names h ∧ Looped (inputs p) (Row p) h t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some t =>
    unfold run at hr
    obtain ⟨h,init,done⟩ := Assign.bind_some_iff.mp hr
    exact ⟨h,t,declared init,looped checked done⟩

end JsProof.Test262.RegExpFlagHook
