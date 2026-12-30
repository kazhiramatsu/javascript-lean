import Test262StringAdvanceIndexCall

/-! Resolve the String method before literal creation. Pass each final scope and heap into the next statement. -/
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

def step (r : Realm) (q : Row) : Option Realm := do
  let h ← method (site q.action.kind) r.heap (text q.subject)
  let x ← delimit q.source
  let (p,i,u) ← createRx language {r with heap := h} x
  guard (RegExpUnicode.allowed p q.subject && q.action.allowed)
  let (v,t) ← invoke ⟨i,x,p,u.scope⟩ q.action q.subject u.heap
  let last ← inspect t v q.expected
  return {u with heap := last}

structure Entering (r : Realm) (q : Row) (x : Literal) (p : Code)
    (i : ObjectId) (u : Realm) : Prop where
  literal : q.source = 47::(x.pattern ++ 47::x.flags)
  safe : x.pattern.all StringAdvanceIndex.safe = true
  unicode : flags x.flags = true
  compiled : compile x.pattern x.flags = some p
  valid : RegExpUnicode.allowed p q.subject = true ∧ q.action.allowed = true
  order : ∃ h, StringMethodLoan.Resolved (site q.action.kind) r.heap (text q.subject) h ∧
    Entered language {r with heap := h} x p i u

theorem full (h : flags f = true) :
    RegExpSplit.full (RegExpFlags.canonical f RegExpFlags.order) = true ∧
    RegExpSplit.full (RegExpSplit.sticky (RegExpFlags.canonical f RegExpFlags.order)) = true := by
  rcases of_decide_eq_true h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem paired (start : Entering r q x p i u)
    (left : q.subject.unitAt k = some a) (right : q.subject.unitAt (k+1) = some b)
    (both : Text.SurrogatePair a b) :
    let f := RegExpFlags.canonical x.flags RegExpFlags.order
    RegExpExec.advance q.subject k (RegExpSplit.full f) = k+2 ∧
    RegExpExec.advance q.subject k (RegExpSplit.full (RegExpSplit.sticky f)) = k+2 ∧
    q.subject.codePointAt k = some (Text.pairPoint a b) := by
  obtain ⟨original,clone⟩ := full start.unicode
  dsimp only
  rw [original,clone]
  have hit := RegExpExec.pair left right both
  exact ⟨hit.1,hit⟩

inductive Step (r : Realm) (q : Row) : Realm → Prop where
  | execute : Entering r q x p i u →
      Invoked ⟨i,x,p,u.scope⟩ q.action q.subject u.heap v h →
      Inspected h v q.expected t → Step r q {u with heap := t}

theorem stepped (ok : step r q = some t) : Step r q t := by
  obtain ⟨h,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,source,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨p,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,allowed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,w⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨y,saw,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨literal,safe,unicode⟩ := delimited source
  have info := entered made
  obtain ⟨_,_,_,_,_,ready,_⟩ := info.initialized
  exact .execute ⟨literal,safe,unicode,ready,
    Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded allowed),h,found start,info⟩
    (invoked call) (inspected saw)

abbrev Program := List Row

def walk : Realm → Program → Option Realm
  | r,[] => some r
  | r,q::qs => do walk (← step r q) qs

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | more : Step r q t → Ran t qs u → Ran r (q::qs) u

theorem walked (ok : walk r qs = some t) : Ran r qs t := by
  induction qs generalizing r with
  | nil => cases ok;exact .done
  | cons q qs ih =>
    obtain ⟨_,act,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped act) (ih rest)

def check (qs : Program) := (walk initial qs).isSome

def Verified (qs : Program) := ∃ t, Ran initial qs t

theorem verified (ok : check qs = true) : Verified qs := by
  cases h : walk initial qs with
  | none => rw [check,h] at ok;cases ok
  | some t => exact ⟨_,walked h⟩

end JsProof.Test262.StringAdvanceIndex
