import ObjectRegExpTrailingEval
import Test262RegExpLine
import Test262RegExpCursorStoreEnvironment
import Test262RegExpLiveCursor
import Test262RegExpFactoryStep

/-! The loop creates one thunk per iteration. The thunk reads the
source variable at call time. A syntax error must have the calling
realm's SyntaxError constructor and the throw skips .source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpLineTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number declare Declared declared)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName)
open JsProof.Test262.RegExpLine (initial evalName)
open Objects.RegExpTrailing (diagnose Failure Bad evaluate Raised)

structure Program where
  table : String
  counter : String
  current : String
  inputs : List Text
  deriving Lean.ToExpr

def condition (p : Program) (a n : Nat) : List Lookup :=
  [binding p.counter (number n),binding p.table (.object a),
    ⟨a,Assign.lengthKey,number p.inputs.length⟩]
def element (p : Program) (a n : Nat) (s : Text) : List Lookup :=
  [binding p.table (.object a),binding p.counter (number n),⟨a,Assign.indexKey n,text s⟩]

def thunk (h : World) := (h.allocate (proto functionPrototype)).2
def source (p : Program) (s : Text) := [evalName,binding p.current (text s)]
def error (h : World) := h.allocate (RegExpFault.fault syntaxPrototype)
def constructor (i : ObjectId) : Lookup := ⟨i,key "constructor",.object syntaxCtor⟩

def expect (p : Program) (s : Text) (h : World) : Option World := do
  if syntaxName.check h && resolve (thunk h) (source p s) && Strings.allowed s then
    let _ ← diagnose s
    let (i,t) := error (thunk h)
    if (constructor i).check t then some t else none
  else none

structure Expected (p : Program) (s : Text) (h t : World) : Prop where
  syntaxError : syntaxName.Read h
  created : h.node h.nodes.length = none ∧
    (thunk h).node h.nodes.length = some (proto functionPrototype)
  reference : Resolved (thunk h) (source p s)
  validText : Text.Representable s
  reason : ∃ e, Bad s e
  fresh : ∀ allow : Text → Bool, allow s = true →
    Raised allow s syntaxPrototype (thunk h) (thunk h).nodes.length t
  checked : (constructor (thunk h).nodes.length).Read t

theorem expected (hit : expect p s h = some t) : Expected p s h t := by
  unfold expect at hit
  split at hit
  next valid =>
    obtain ⟨a,small⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ctor,refs⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,bad,done⟩ := Assign.bind_some_iff.mp hit
    dsimp only at done
    split at done
    next found =>
      cases done
      have why := RegExpTrailing.diagnosed bad
      let f := proto functionPrototype
      exact ⟨Lookup.read ctor,⟨h.allocate_fresh f,h.node_allocate f⟩,resolved refs,
        Strings.allowed_iff.mp small,⟨e,why⟩,
        fun allow grant => RegExpTrailing.raises allow grant why syntaxPrototype (thunk h),
        Lookup.read found⟩
    next => cases done
  next => cases hit

theorem Expected.skipped (ok : Expected p s h t) (permit : allow s = true)
    (readSource : Objects.Value → World → Option (Outcome State Objects.Value)) :
    Outcome.after (evaluate allow s syntaxPrototype (thunk h)) readSource =
      some (.throwValue (.object (thunk h).nodes.length),t) :=
  (ok.fresh allow permit).skips readSource

def increment (p : Program) (n : Nat) (h : World) :=
  if (binding p.counter (number n)).check h then
    GlobalVar.write globalId h (key p.counter) (number n) (number (n+1))
  else none

def Incremented (p : Program) (n : Nat) (h t : World) :=
  (binding p.counter (number n)).Read h ∧ RegExpFactory.Incremented n ∧
  (∀ strict, GlobalVar.Assigned globalId StringScripts.getter strict h (key p.counter)
    (number n) (number (n+1)) t)

theorem incremented (small : n+1 ≤ 2^53) (ok : increment p n h = some t) :
    Incremented p n h t := by
  unfold increment at ok
  split at ok
  next read => exact ⟨Lookup.read read,RegExpFactory.incremented small,
    GlobalVar.assigned StringScripts.getter ok⟩
  next => cases ok

def visit (p : Program) (a n : Nat) (s : Text) (h : World) : Option World := do
  if n < p.inputs.length ∧ p.inputs.length ≤ 2^53 ∧ resolve h (condition p a n) ∧
      resolve h (element p a n s) then
    let u ← place h p.current (text s)
    let t ← expect p s u
    increment p n t
  else none

structure Visited (p : Program) (a n : Nat) (s : Text) (h t : World) : Prop where
  guardRead : Resolved h (condition p a n)
  continues : (Number.ofNat n).lt (.ofNat p.inputs.length) = true
  tableRead : Resolved h (element p a n s)
  body : ∃ u v, Placed h p.current (text s) u ∧ Expected p s u v ∧ Incremented p n v t

theorem visited (ok : visit p a n s h = some t) : Visited p a n s h t := by
  unfold visit at ok
  split at ok
  next yes =>
    obtain ⟨less,small,refs,table⟩ := yes
    have safe := Nat.le_trans less small
    obtain ⟨u,first,middle⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,body,inc⟩ := Assign.bind_some_iff.mp middle
    exact ⟨resolved refs,(Number.natural_lt (Nat.le_of_succ_le safe) small).trans
      (decide_eq_true less),resolved table,u,v,placed first,expected body,incremented safe inc⟩
  next => cases ok

end JsProof.Test262.RegExpLineTable
