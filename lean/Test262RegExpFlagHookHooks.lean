import Test262RegExpLiveCursor
import ObjectRegExpReplaceCursor
import ObjectRegExpContextEntry

/-! Own valueOf checks the captured Script binding and changes it
before returning a primitive Number. Method invocation requires the
allocated receiver and an empty argument list. -/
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
open RegExpRecompile (original scope)

structure Hook where
  name : String
  obj : ObjectId
  fn : ObjectId
  expected : Bool
  write : Bool
  answer : Nat

structure Body where
  expected : Bool
  write : Bool
  answer : Nat
  deriving Lean.ToExpr

def bool (b : Bool) := Objects.Value.primitive (.flag b)

def install (n : Names) (b : Body) (i : ObjectId) (h : World) : Option (Hook × World) := do
  if (RegExpBirth.lookup n.receiver i).check h then
    let (j,t) := h.allocate (proto 0)
    let (fn,u) := t.allocate (proto functionPrototype)
    let a ← put (u.setNode j (RegExpLiveCursor.literal fn)) i lastKey (.object j)
    return (⟨n.result,j,fn,b.expected,b.write,b.answer⟩,a)
  else none

def Installed (n : Names) (b : Body) (i : ObjectId) (h : World) (x : Hook) (a : World) :=
  (RegExpBirth.lookup n.receiver i).Read h ∧ ∃ j t fn u, h.allocate (proto 0) = (j,t) ∧
    t.allocate (proto functionPrototype) = (fn,u) ∧ h.node j = none ∧ t.node fn = none ∧
    x = ⟨n.result,j,fn,b.expected,b.write,b.answer⟩ ∧
    Objects.Set StringScripts.getter (u.setNode j (RegExpLiveCursor.literal fn)) i lastKey
      (.object j) (.object i) 3 (.normal true,a)

theorem installed (ok : install n b i h = some (x,a)) : Installed n b i h x a := by
  unfold install at ok
  split at ok
  next lhs =>
    dsimp only at ok
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨Lookup.read lhs,_,_,_,_,rfl,rfl,h.allocate_fresh (proto 0),
      (h.allocate (proto 0)).2.allocate_fresh (proto functionPrototype),rfl,written hit⟩
  next => cases ok

def invoke (x : Hook) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if fn = .object x.fn ∧ recv = .object x.obj ∧ args = [] ∧
      (result x.name (bool x.expected)).check h = true then
    let t ← place h x.name (bool x.write)
    return (.normal (.primitive (.number (.ofNat x.answer))),t)
  else none

theorem invoked (ok : invoke x h fn recv args = some out) :
    fn = .object x.fn ∧ recv = .object x.obj ∧ args = [] ∧
    (result x.name (bool x.expected)).Read h ∧ Placed h x.name (bool x.write) out.2 ∧
    out.1 = .normal (.primitive (.number (.ofNat x.answer))) := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨f,r,l,a⟩ := yes
    obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨f,r,l,Lookup.read a,placed hit,rfl⟩
  next => cases ok

def ops (x : Hook) (i : ObjectId) (p : Parsed) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
    getter := StringFlags.getter (scope i (original p))
    strings.conversion := ⟨StringScripts.lookup,fun _ v => decide (v = .object x.fn),invoke x⟩}

def slots (i : ObjectId) (r : Objects.RegExpContext.Rule) : Objects.RegExpContext.Entry.Slots :=
  fun j => if i = j then some r else none

def library (x : Hook) (i : ObjectId) (p : Parsed) (r : Objects.RegExpContext.Rule) :
    Objects.RegExpMatches.Ops State where
  exec := Objects.RegExpContext.Entry.dispatch (ops x i p) (slots i r) builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun _ => 1

theorem intrinsic (lookup : RegExpExec.Read (library x i p r).exec h i RegExpExec.execKey
    (.normal (.object builtinExec),h)) :
    RegExpExec.Executes (library x i p r).exec h i s out ↔
      Objects.RegExpContext.Executed (ops x i p) r h i s out := by
  have brand : slots i r i = some r := by rw [slots,ite_eq_left rfl]
  exact Objects.RegExpContext.Entry.executes (ops := ops x i p) (fn := builtinExec) lookup brand

end JsProof.Test262.RegExpFlagHook
