import Test262RegExpSpaceProbeRealm

/-! Read raw \\s and \\S or either as a single class element under
an optional complement. The six spellings take the same exec path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpSpaceProbe
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpClassCapture (invoke invoked Invoked)
open RegExpCore (Class AnswerId)

def predicate (upper negated : Bool) : Class :=
  ⟨[if upper then .except .space else .space],negated⟩

theorem membership (upper negated : Bool) (n : Nat) :
    (predicate upper negated).accepts false n =
    if upper == negated then NumericText.space n else !(NumericText.space n) := by
  cases upper <;> cases negated
  · change ((NumericText.space n || false) || false) = NumericText.space n
    rw [Bool.or_false,Bool.or_false]
  · change (!((NumericText.space n || false) || false)) = !NumericText.space n
    rw [Bool.or_false,Bool.or_false]
  · change ((!NumericText.space n || false) || false) = !NumericText.space n
    rw [Bool.or_false,Bool.or_false]
  · change (!((!NumericText.space n || false) || false)) = NumericText.space n
    rw [Bool.or_false,Bool.or_false,Bool.not_not]

structure Rule where
  upper : Bool
  negated : Bool
  unicode : Bool

def Rule.test (r : Rule) := predicate r.upper r.negated

def decode : Text → Option (Nat × Bool)
  | [94,92,c,43,36] => some (c,false)
  | [94,91,92,c,93,43,36] => some (c,false)
  | [94,91,94,92,c,93,43,36] => some (c,true)
  | _ => none

def compile (s f : Text) : Option Rule := do
  let (c,b) ← decode s
  guard (c = 115 ∨ c = 83)
  guard (f = [] ∨ f = [117])
  return ⟨c == 83,b,!f.isEmpty⟩

def Rule.Executed (r : Rule) (h : World) (i : ObjectId) (s : Text) (out : Outcome State AnswerId) :=
  if r.unicode then
    RegExpUnicode.Executed .ecma2025 ops (RegExpWhole.code r.test) h i s out
  else RegExpCore.Executed ops (RegExpWhole.code r.test) h i s out

theorem run_iff (r : Rule) :
    RegExpWhole.execute ops r.test r.unicode h i s = some out ↔ r.Executed h i s out := by
  unfold Rule.Executed
  cases r.unicode with
  | false => rw [RegExpWhole.unit_exec];exact RegExpCore.run_iff
  | true => rw [RegExpWhole.point_exec];exact RegExpUnicode.run_iff

def language : RegExpSetSite.Language Rule where
  compile := compile
  accepts r := RegExpWhole.allowed r.test r.unicode
  run r := RegExpWhole.execute ops r.test r.unicode
  Executed := Rule.Executed
  checked := run_iff _

structure Row where
  source : Literal
  unequal : Bool
  expected : Bool
  deriving Lean.ToExpr

def Row.result (r : Row) (a : AnswerId) := if r.unequal then a.isSome else a.isNone

def input (n : String) (s : Text) : Lookup := ⟨globalId,key n,.primitive (.text s)⟩

def step (n : String) (s : Text) (r : StringFlags.Realm) (x : Row) : Option StringFlags.Realm := do
  let (code,i,u) ← createRx language r x.source
  if (input n s).check u.heap then
    let (a,t) ← invoke language code i s u.heap
    if x.result a = x.expected then some {u with heap := t} else none
  else none

def Step (n : String) (s : Text) (r : StringFlags.Realm) (x : Row) (y : StringFlags.Realm) :=
  ∃ code i u a, Entered language r x.source code i u ∧
    (input n s).Read u.heap ∧ Invoked language code i s u.heap a y.heap ∧
    x.result a = x.expected ∧ y.scope = u.scope

theorem stepped (ok : step n s r x = some y) : Step n s r x y := by
  obtain ⟨⟨code,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next found =>
    obtain ⟨⟨a,t⟩,call,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next valid =>
      cases done
      exact ⟨code,i,u,a,entered made,Lookup.read found,invoked call,valid,rfl⟩
    next => cases done
  next => cases rest

end JsProof.Test262.RegExpSpaceProbe
