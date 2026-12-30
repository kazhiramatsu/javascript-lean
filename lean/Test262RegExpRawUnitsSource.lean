import Test262RegExpRawUnitsCompile

/-! Distinguish the source text of a RegExp literal, a complete direct
eval Script, and constructor arguments. The restricted pattern grammar
rejects body slashes, comments, line breaks, trailing code and flags
other than a single u or no flag. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpSteps (ops)
open RegExpCore (AnswerId Code)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

inductive Source where
  | literal (s : Text)
  | evaluated (s : Text)
  | construct (pattern flags : Text)
  deriving Lean.ToExpr

def validFlags : Text → Bool
  | [] | [117] => true
  | _ => false

def safe (u : Nat) : Bool := ![10,13,47,0x2028,0x2029].contains u

def divide : Text → Option (Text × Text)
  | [] => none
  | c::cs => if c = 47 then some ([],cs) else do
    guard (safe c)
    let (s,f) ← divide cs
    return (c::s,f)

theorem divided (ok : divide s = some (body,flags)) :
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

def delimit (s : Text) : Option Literal := do
  let 47::body := s | none
  let (p,f) ← divide body
  guard (validFlags f && !p.isEmpty && !(p.head? == some 42))
  return ⟨p,f⟩

structure Delimited (s : Text) (x : Literal) : Prop where
  spelling : s = 47::(x.pattern ++ 47::x.flags)
  safeBody : x.pattern.all safe = true
  starts : (!x.pattern.isEmpty && !(x.pattern.head? == some 42)) = true
  flags : validFlags x.flags = true

theorem delimited (ok : delimit s = some x) : Delimited s x := by
  unfold delimit at ok
  split at ok
  next =>
    obtain ⟨⟨p,f⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,allowed,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨eq,all⟩ := divided hit
    obtain ⟨path,first⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded allowed)
    obtain ⟨flags,nonempty⟩ := Bool.and_eq_true_iff.mp path
    exact ⟨congrArg (47 :: ·) eq,all,Bool.and_eq_true_iff.mpr ⟨nonempty,first⟩,flags⟩
  next => cases ok

def Source.read (h : World) : Source → Option Literal
  | .literal s => delimit s
  | .evaluated s => if evalName.check h && Strings.allowed s then delimit s else none
  | .construct p f => if ctorName.check h then some ⟨p,f⟩ else none

def Source.allowed (permit : Text → Bool) : Source → Prop
  | .evaluated s => permit s = true
  | _ => True

inductive Read (r : Realm) : Source → Literal → Prop where
  | literal : Delimited s x → Read r (.literal s) x
  | evaluated : evalName.Read r.heap → Text.Representable s → Delimited s x →
      Read r (.evaluated s) x
  | construct : ctorName.Read r.heap →
      StringFlags.isRegExp r.scope r.heap (.primitive (.text p)) = some (.normal false,r.heap) →
      Read r (.construct p f) ⟨p,f⟩

theorem source_read {r : Realm} (ok : Source.read r.heap src = some x) : Read r src x := by
  cases src with
  | literal s => exact .literal (delimited ok)
  | evaluated s =>
    rw [Source.read] at ok
    split at ok
    next yes =>
      obtain ⟨path,valid⟩ := Bool.and_eq_true_iff.mp yes
      exact .evaluated (Lookup.read path) (Strings.allowed_iff.mp valid) (delimited ok)
    next => cases ok
  | construct p f =>
    rw [Source.read] at ok
    split at ok
    next yes => cases ok;exact .construct (Lookup.read yes) rfl
    next => cases ok

end JsProof.Test262.RegExpRawUnits
