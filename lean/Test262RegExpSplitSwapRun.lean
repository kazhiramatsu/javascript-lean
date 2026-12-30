import Test262RegExpSplitSwapClone

/-! Both Script variables are instantiated before the literal.
The limit object is evaluated only after symbol lookup. Read the
returned array's actual length through the saved result binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitSwap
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
open RegExpTextSeparator (Source initial make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpExecArguments (read saw Saw)

structure Program where
  name : String
  dest : String
  source : Source
  input : Text
  limit : Nat
  expected : Nat
  deriving Lean.ToExpr

def path (p : Program) (i : ObjectId) :=
  RegExpBirth.lookup p.name i :: Kind.split.path i

def beginCase (p : Program) : Option (Site × World) := do
  let a ← GlobalVar.introduce globalId initial (key p.name)
  let b ← GlobalVar.introduce globalId a (key p.dest)
  let (rx,i,r) ← make p.source b
  let h ← place r.heap p.name (.object i)
  if resolve h (path p i) then
    let (q,t) := literal h p.limit
    return (⟨p.source,rx,i,r.scope,q⟩,t)
  else none

def Began (p : Program) (x : Site) (t : World) :=
  ∃ a b r h, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.name) a ∧
    GlobalVar.Introduced globalId strict a (key p.dest) b) ∧
    Created p.source b x.pattern x.receiver r ∧ x.source = p.source ∧ x.scope = r.scope ∧
    Placed r.heap p.name (.object x.receiver) h ∧ Resolved h (path p x.receiver) ∧
    LiteralLimit h p.limit x.lim t

theorem began (ok : beginCase p = some (x,t)) : Began p x t := by
  obtain ⟨a,name,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,dest,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨_,_,r⟩,mk,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨h,set,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next seen =>
    cases done
    exact ⟨a,b,r,h,fun q => ⟨GlobalVar.introduced name q,GlobalVar.introduced dest q⟩,
      created mk,rfl,rfl,placed set,resolved seen,limit rfl⟩
  next => cases done

def run (p : Program) : Option World := do
  let (x,h) ← beginCase p
  let (i,t) ← prepare x p.input h
  let u ← save p.dest (.object i) t
  if read u i Assign.lengthKey (.number (.ofNat p.expected)) then some u else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ x h i t u, Began p x h ∧ Ordered x p.input h i t ∧
    RegExpSplit.Applied (ops x) h (.object x.receiver) (text p.input) (.object x.lim.owner)
      (.normal (.object i),t) ∧
    Saved p.dest (.object i) t u ∧ Saw u i Assign.lengthKey (.number (.ofNat p.expected))

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some u =>
    unfold run at hr
    obtain ⟨⟨x,h⟩,init,tail⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨⟨i,t⟩,work,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,store,done⟩ := Assign.bind_some_iff.mp tail
    split at done
    next read =>
      cases done
      exact ⟨x,h,i,t,u,began init,(prepared work).1,(prepared work).2,saved store,saw read⟩
    next => cases done

end JsProof.Test262.RegExpSplitSwap
