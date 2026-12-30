import Test262RegExpFlagSwapMiss

/-! Definition precedes construction. The subject is read from its
Script variable only after resolving Symbol.replace. The receiver and
stored result use the actual variable identities from the source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagSwap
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
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open RegExpLiveCursor (construct Constructed constructed result)

structure Program where
  flag : Flag
  name : String
  input : String
  dest : String
  pattern : Text
  subject : Text
  subst : Text
  expected : Text
  deriving Lean.ToExpr

def names (p : Program) : RegExpLiveCursor.Names := ⟨p.name,p.input,p.dest⟩

def start (p : Program) : Option (Context × World) := do
  let h ← RegExpLiveCursor.declare (names p)
  let (a,t) ← define h p.flag
  let (i,m) ← construct p.name p.pattern [103] t
  let some ⟨s,f,.units rule⟩ := m.slots i | none
  let u ← place m.heap p.input (text p.subject)
  return (⟨⟨i,s,f,rule⟩,a,u.nodes.length⟩,u)

def Started (p : Program) (c : Context) (u : World) :=
  ∃ h t m, RegExpLiveCursor.Declared (names p) h ∧ Defined h p.flag c.getter t ∧
    StringFlags.isRegExp {} t (text p.pattern) = some (.normal false,t) ∧
    Constructed p.name p.pattern [103] t c.receiver.id m ∧
    m.slots c.receiver.id = some c.receiver.prior ∧
    Placed m.heap p.input (text p.subject) u ∧ c.arrow = u.nodes.length

theorem started (ok : start p = some (c,u)) : Started p c u := by
  unfold start at ok
  obtain ⟨h,decl,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,t⟩,put,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨i,m⟩,made,tail⟩ := Assign.bind_some_iff.mp tail
  dsimp only at tail
  split at tail
  next s f rule slot =>
    obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    exact ⟨h,t,m,RegExpLiveCursor.declared decl,defined put,rfl,constructed made,slot,
      placed set,rfl⟩
  next => cases tail

def path (p : Program) (c : Context) :=
  RegExpBirth.lookup p.name c.receiver.id :: (Kind.replace.path c.receiver.id ++
    [result p.input (text p.subject)])

def run (p : Program) : Option World := do
  let (c,h) ← start p
  if resolve h (path p c) then
    let t ← replace c p.subject p.subst h
    let u ← save p.dest (text p.subject) t
    if p.subject = p.expected then some u else none
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ c h t u, Started p c h ∧ Resolved h (path p c) ∧ Finished c p.subject p.subst h t ∧
    Saved p.dest (text p.subject) t u ∧ p.subject = p.expected

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some u =>
    unfold run at hr
    obtain ⟨⟨c,h⟩,init,tail⟩ := Assign.bind_some_iff.mp hr
    dsimp only at tail
    split at tail
    next refs =>
      obtain ⟨t,ran,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
      split at done
      next eq => cases done; exact ⟨c,h,t,u,started init,resolved refs,finished ran,saved set,eq⟩
      next => cases done
    next => cases tail

end JsProof.Test262.RegExpFlagSwap
