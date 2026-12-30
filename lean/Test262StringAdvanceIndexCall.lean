import Test262StringAdvanceIndexProtocol

/-! Only primitive string equality and ordinary dense array comparisons are admitted. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

def safe (u : Nat) : Bool := ![10,13,47,0x2028,0x2029].contains u

def divide : Text → Option (Text × Text)
  | [] => none
  | c::cs => if c = 47 then some ([],cs) else do
    guard (safe c)
    let (s,f) ← divide cs
    return (c::s,f)

theorem divided {flags : Text} (ok : divide s = some (body,flags)) :
    s = body ++ 47::flags ∧ body.all safe = true := by
  induction s generalizing body with
  | nil => cases ok
  | cons c cs ih =>
    rw [divide] at ok
    split at ok
    next eq => cases ok;subst c;exact ⟨rfl,rfl⟩
    next =>
      obtain ⟨_,allowed,b⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨z,v⟩,recursed,done⟩ := Assign.bind_some_iff.mp b
      cases done
      obtain ⟨eq,all⟩ := ih recursed
      exact ⟨congrArg (c :: ·) eq,Bool.and_eq_true_iff.mpr ⟨RegExpRangeInvalid.guarded allowed,all⟩⟩

def delimit : Text → Option Literal
  | 47::s => do
    let (p,f) ← divide s
    guard (flags f && !p.isEmpty && !(p.head? == some 42))
    return ⟨p,f⟩
  | _ => none

theorem delimited (ok : delimit s = some x) :
    s = 47::(x.pattern ++ 47::x.flags) ∧ x.pattern.all safe = true ∧
    flags x.flags = true := by
  unfold delimit at ok
  split at ok
  next t =>
    obtain ⟨⟨p,f⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,ready,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨spell,allowed⟩ := divided hit
    exact ⟨congrArg (47 :: ·) spell,allowed,(Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded ready)).1).1⟩
  next => cases ok

inductive Expected where
  | scalar (s : Text)
  | array (xs : List Text)
  deriving Lean.ToExpr

structure Row where
  action : Method
  subject : Text
  source : Text
  expected : Expected
  deriving Lean.ToExpr

def inspect (h : World) : Objects.Value → Expected → Option World
  | .primitive (.text actual),.scalar e =>
    if Strings.allowed e && Harness.same (.text actual) (.text e) then some h else none
  | .object i,.array xs => if xs.all Strings.allowed then
    RegExpGroupView.checkArray h i (xs.map Values.Datum.text) else none
  | _,_ => none

inductive Inspected (h : World) : Objects.Value → Expected → World → Prop where
  | scalar : Text.Representable e → Harness.same (.text a) (.text e) = true →
      Inspected h (text a) (.scalar e) h
  | array : xs.all Strings.allowed = true →
      RegExpGroupView.ComparedTo h i (xs.map Values.Datum.text) t →
      Inspected h (.object i) (.array xs) t

theorem inspected (ok : inspect h v e = some t) : Inspected h v e t := by
  unfold inspect at ok
  split at ok
  next a s =>
    split at ok
    next valid =>
      cases ok
      obtain ⟨good,observed⟩ := Bool.and_eq_true_iff.mp valid
      exact .scalar (Strings.allowed_iff.mp good) observed
    next => cases ok
  next =>
    split at ok
    next allowed => exact .array allowed (RegExpGroupView.compared ok)
    next => cases ok
  next => cases ok

end JsProof.Test262.StringAdvanceIndex
