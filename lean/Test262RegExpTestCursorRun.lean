import ObjectRegExpContextCommit
import Test262RegExpModifier
import Test262RegExpLiveCursor
import Test262RegExpExecArguments
import Test262RegExpArrowScan

/-! Every iteration allocates a distinct RegExp literal, rebinds the
same global and executes test before observing its lastIndex. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTestCursor
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
open Objects.RegExpContext (CursorWrite cursor_write)
open RegExpSteps (ops)

structure Row where
  source : RegExpModifier.Source
  subject : Text
  expected : Nat
  deriving Lean.ToExpr

structure Program where
  name : String
  rows : List Row
  deriving Lean.ToExpr

def step (n : String) (r : StringFlags.Realm) (x : Row) : Option StringFlags.Realm := do
  let (lit,i,u) ← createRx r x.source
  let h ← place u.heap n (.object i)
  if (RegExpBirth.lookup n i).check h && lit.rule.header.stateful then
    let (.normal _,t) ← invoke lit.rule i .test (.text x.subject) h | none
    if (RegExpBirth.lookup n i).check t && read t i lastKey (.number (.ofNat x.expected))
    then some {u with heap := t} else none
  else none

structure Tested (n : String) (x : Row) (lit : Literal) (i : ObjectId) (h t : World) : Prop where
  before : (RegExpBirth.lookup n i).Read h
  call : ∃ answer, Invoked lit.rule i .test (.text x.subject) h (.normal answer,t) ∧
    ∃ s u, Strings.Coerced ops.strings h (.primitive (.text x.subject)) .string
      ops.strings.codec.asText (.normal s,u) ∧
      CursorWrite ops lit.rule u i s answer t
  after : (RegExpBirth.lookup n i).Read t
  index : Saw t i lastKey (.number (.ofNat x.expected))

def Step (n : String) (r : StringFlags.Realm) (x : Row) (y : StringFlags.Realm) :=
  ∃ lit i u h, Entered r x.source lit i u ∧ Placed u.heap n (.object i) h ∧
    Tested n x lit i h y.heap ∧ y.scope = u.scope

theorem stepped (ok : step n r x = some y) : Step n r x y := by
  unfold step at ok
  obtain ⟨⟨lit,i,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,put,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next bound =>
    obtain ⟨name,active⟩ := Bool.and_eq_true_iff.mp bound
    obtain ⟨_,call,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next answer t =>
      split at ok
      next valid =>
        cases ok
        obtain ⟨finalName,readIndex⟩ := Bool.and_eq_true_iff.mp valid
        have testStep := invoked call
        obtain ⟨s,v,cast,_,executed⟩ := testStep.entered
        exact ⟨lit,i,u,h,entered made,placed put,⟨Lookup.read name,
          ⟨answer,testStep,s,v,cast,cursor_write executed active⟩,Lookup.read finalName,
          saw readIndex⟩,rfl⟩
      next => cases ok
    next => cases ok
  next => cases ok

def execute (n : String) : StringFlags.Realm → List Row → Option StringFlags.Realm
  | r,[] => some r
  | r,x :: xs => do execute n (← step n r x) xs

inductive Ran (n : String) : StringFlags.Realm → List Row → StringFlags.Realm → Prop where
  | done : Ran n r [] r
  | next : Step n r x u → Ran n u xs t → Ran n r (x::xs) t

theorem ran (hit : execute n r rows = some t) : Ran n r rows t := by
  induction rows generalizing r with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def start (n : String) := GlobalVar.introduce globalId RegExpModifier.initial.heap (key n)

def run (p : Program) : Option StringFlags.Realm := do
  let h ← start p.name
  execute p.name ⟨h,{}⟩ p.rows

def check (p : Program) := !p.rows.isEmpty && (run p).isSome

def Verified (p : Program) :=
  p.rows.isEmpty = false ∧ ∃ h t, (∀ strict,
    GlobalVar.Introduced globalId strict RegExpModifier.initial.heap (key p.name) h) ∧
    Ran p.name ⟨h,{}⟩ p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at done;cases done
  | some t =>
    obtain ⟨h,decl,worked⟩ := Assign.bind_some_iff.mp hit
    exact ⟨(by cases e : p.rows.isEmpty <;> rw [e] at valid <;> first | rfl | cases valid),h,t,GlobalVar.introduced decl,ran worked⟩

end JsProof.Test262.RegExpTestCursor
