import Test262ClassGrammarInstall
import Test262ClassGrammarVerify

/-!
Only direct own reads are used here. A getter runs in the original
receiver with no arguments. Construction uses the installed instance
layer. Property helper calls retain their final heap.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

def Destination.resolve (d : Destination) (h : Store) : Option (ObjectId × Store) := do
  match d.base with
  | .fresh =>
    let (.normal id,after) ← construct (applyCode 1) h d.name | none
    return (id,after)
  | .ctor | .proto =>
    let c ← lookup d.name h.extra.classes
    return (if d.base = .ctor then c.ctor else c.proto,h)

def readDescriptor (h : Store) (i : ObjectId) : Descriptor → Option (JSVal × Store)
  | .data v .. => some (v,h)
  | .accessor none .. => some (.undef,h)
  | .accessor (some getter) .. => do
    let (.normal v,after) ← applyCode 1 getter i .undef h | none
    return (.primitive v,after)

def Reference.read (r : Reference) (h : Store) : Option (JSVal × Store) := do
  let (i,after) ← r.source.resolve h
  let o ← after.node i
  let k ← nameKey r.key
  readDescriptor after i (← o.own k)

def Operand.evaluate (h : Store) : Operand → Option (JSVal × Store)
  | .number n => some (.primitive (.number (.ofNat n)),h)
  | .reference r => r.read h

inductive Observation where
  | own
  | equal (same : Bool) (x y : JSVal)
  | probe (writable : Bool)
  deriving Repr, DecidableEq

def observe (h : Store) : Assertion → Option (Observation × Store)
  | .own target key => do
    let (i,next) ← target.resolve h
    let o ← next.node i
    let _ ← o.own (.string key)
    return (.own,next)
  | .equal same lhs rhs => do
    let (v,first) ← lhs.read h
    let (w,after) ← rhs.evaluate first
    if Properties.same v w = same then return (.equal same v w,after)
    none
  | .verify name key writable => do
    let after ← probe h name key writable
    return (.probe writable,after)

inductive Observed (h : Store) : Assertion → Observation → Store → Prop where
  | own {target : Destination} {o : Object} :
      target.resolve h = some (i,after) → after.node i = some o →
      o.own (.string key) = some d → Harness.Returns none (.flag true) .undef →
      Observed h (.own target key) .own after
  | equal {lhs : Reference} {rhs : Operand} :
      lhs.read h = some (x,middle) → rhs.evaluate middle = some (y,after) →
      (x = y ↔ same = true) → Observed h (.equal same lhs rhs) (.equal same x y) after
  | verify : Verified h name key writable after →
      Observed h (.verify name key writable) (.probe writable) after

theorem observed {h a event after} (ok : observe h a = some (event,after)) :
    Observed h a event after := by
  cases a with
  | own dest key =>
    rw [observe] at ok
    obtain ⟨⟨_,_⟩,target,ok⟩ := splitBind ok
    obtain ⟨_,node,ok⟩ := splitBind ok
    obtain ⟨_,own,ok⟩ := splitBind ok
    cases ok
    exact .own target node own .assertTrue
  | equal same lhs rhs =>
    rw [observe] at ok
    obtain ⟨⟨x,_⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨y,_⟩,second,ok⟩ := splitBind ok
    change (if Properties.same x y = same then some _ else none) = some _ at ok
    split at ok
    · rename_i matchValue
      cases ok
      refine .equal first second ?_
      rw [← matchValue,Properties.same_iff]
    · cases ok
  | verify =>
    rw [observe] at ok
    obtain ⟨_,checked,ok⟩ := splitBind ok
    cases ok
    exact .verify (verified checked)

def runChecks (h : Store) : List Assertion → Option (List Observation × Store)
  | [] => some ([],h)
  | a::as => do
    let (first,next) ← observe h a
    let (trace,final) ← runChecks next as
    return (first::trace,final)

inductive Checked : Store → List Assertion → List Observation → Store → Prop where
  | done : Checked h [] [] h
  | next : Observed h a first middle → Checked middle rest tail final →
      Checked h (a::rest) (first::tail) final

theorem checked {h tests trace final} (ok : runChecks h tests = some (trace,final)) :
    Checked h tests trace final := by
  induction tests generalizing h trace with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [runChecks] at ok
    obtain ⟨⟨_,_⟩,initial,ok⟩ := splitBind ok
    obtain ⟨⟨_,_⟩,tail,ok⟩ := splitBind ok
    cases ok
    exact .next (observed initial) (ih tail)

theorem Checked.count {h tests trace final} (ok : Checked h tests trace final) :
    trace.length = tests.length := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih
end JsProof.Test262.Classes.Grammar
