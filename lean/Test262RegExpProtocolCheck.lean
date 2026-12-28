import Test262RegExpProtocolRealm

/-! Assertions shared by calls to symbolic RegExp methods. Observe
Test262Error through the ordinary constructor property of the object
actually thrown. A normal completion never discharges assert.throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProtocol
open Objects
open Values (Datum Text)
open StringScripts (State World)
open StringCast (Fields Frame)
open RegExpMatch (resolve Resolved resolved)

inductive Expected where
  | same (d : Datum)
  | nonNull
  | failure (harness : Bool)
  | ignore
  deriving Lean.ToExpr

def inspect : Expected → Outcome State Objects.Value → Option World
  | .failure b,(.typeError,h) => StringIterationError.matchesError b h .typeError
  | .failure b,(.throwValue v,h) => StringIterationError.matchesError b h (.throwValue v)
  | .ignore,(.normal _,h) => some h
  | .same d,(.normal (.primitive v),h) => if Harness.same v d then some h else none
  | .nonNull,(.normal v,h) => if v = .primitive .null then none else some h
  | _,_ => none

inductive Observed : Expected → Outcome State Objects.Value → World → Prop where
  | typeError : StringIterationError.Observed b h .typeError t →
      Observed (.failure b) (.typeError,h) t
  | raised : StringIterationError.Observed b h (.throwValue v) t →
      Observed (.failure b) (.throwValue v,h) t
  | ignore : Observed .ignore (.normal v,h) h
  | same : Harness.same v d = true → Observed (.same d) (.normal (.primitive v),h) h
  | nonNull : v ≠ .primitive .null → Observed .nonNull (.normal v,h) h

theorem observed (ok : inspect x out = some t) : Observed x out t := by
  unfold inspect at ok
  split at ok
  · exact .typeError (StringIterationError.observed ok)
  · exact .raised (StringIterationError.observed ok)
  · cases ok;exact .ignore
  · split at ok
    next yes => cases ok;exact .same yes
    next => cases ok
  · split at ok
    next => cases ok
    next ne => cases ok;exact .nonNull ne
  · cases ok

structure Instance where
  context : RegExpCursor.Context
  flags : Text

inductive Target where
  | literal (source : RegExpSyntax.Literal)
  | borrowed (self : Operand)
  deriving Lean.ToExpr

def prepare (k : Kind) (slot : Slot) (h : World) :
    Target → Option (Option Instance × Objects.Value × World)
  | .literal pat =>
    let (c,t) := RegExpCursor.create pat h
    if resolve t (k.path c.id) then some (some ⟨c,pat.flags⟩,.object c.id,t)
    else none
  | .borrowed self => do
    if resolve h k.loan then return (none,← Operand.eval h slot self,h)
    else none

inductive Prepared (k : Kind) (slot : Slot) (h : World) :
    Target → Option Instance → Objects.Value → World → Prop where
  | literal : RegExpCursor.create pat h = (c,t) → Resolved t (k.path c.id) →
      Prepared k slot h (.literal pat) (some ⟨c,pat.flags⟩) (.object c.id) t
  | borrowed : Resolved h k.loan → Evaluated h slot self v →
      Prepared k slot h (.borrowed self) none v h

theorem prepared (ok : prepare k slot h target = some (source,v,t)) :
    Prepared k slot h target source v t := by
  cases target with
  | literal pat =>
    rw [prepare] at ok
    dsimp only at ok
    split at ok
    next yes => cases ok;exact .literal rfl (resolved yes)
    next => cases ok
  | borrowed self =>
    rw [prepare] at ok
    split at ok
    next yes =>
      obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .borrowed (resolved yes) (evaluated hit)
    next => cases ok

end JsProof.Test262.RegExpProtocol
