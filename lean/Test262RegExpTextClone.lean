import Test262RegExpTextCall
import RegExpPropertyData0

/-! The builtin species path takes the internal original source even
when a different spelling could be exposed by RegExp.prototype.source.
Compile the actual matcher's flags and pattern. Neither the caller's
spelling order nor a fallback to a printed source drives execution. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextClone
open Objects
open StringScripts (World State)
open StringMatchIterator (ctor)
open RegExpBorrowedText (Call Literal Compiled mode)
open JsProof.RegExp.Property.UCD (item0)
open RegExpMatch (Construct resolve Resolved resolved)

def ascii (neg : Bool) := RegExpTable.character item0.table neg

theorem ascii_iff (valid : c < 0x110000) :
    (ascii neg).accepts false c = true ↔
      JsProof.RegExp.Property.Atom.accepts ⟨item0.table,neg⟩ c :=
  RegExpTable.exact_escape (tree := item0.table) (by decide) valid

def asciiMode : Values.Text → Option Bool
  | [92,112,123,65,83,67,73,73,125] => some false
  | [92,80,123,65,83,67,73,73,125] => some true
  | _ => none

def compile (r : Literal) : Option Compiled := do
  match asciiMode r.raw with
  | none => RegExpBorrowedText.compile r
  | some neg =>
    let m ← mode r.flags
    guard m.full
    return ⟨⟨.one (ascii neg),0,m.global,false,false⟩,true⟩

theorem ascii_mode (ok : asciiMode r.raw = some neg) (yes : compile r = some c) :
    c.full = true ∧ c.code.pattern = .one (ascii neg) := by
  rw [compile,ok] at yes
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp yes
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨rfl,rfl⟩

def constructor (x : Call) : RegExpConstructor.Ops State :=
  let base := RegExpMatch.nativeOps (RegExpMatches.scope (some x.inst)) x.context.id none
  {base with
    original := fun i => if i = x.context.id then some x.literal.raw else none
    accepts := fun s f => (compile ⟨s,f⟩).isSome}

def construct (x : Call) : Construct := fun h c i flags =>
  if c = ctor then RegExpConstructor.run (constructor x) h i flags else none

theorem constructed (ok : construct x h c i flags = some out) :
    c = ctor ∧ RegExpConstructor.Built (constructor x) h i flags out := by
  unfold construct at ok
  split at ok
  next yes => exact ⟨yes,RegExpConstructor.run_iff.mp ok⟩
  next => cases ok

theorem source (x : Call) (isRx : Bool) (h : World) :
    RegExpConstructor.select (constructor x) x.context.id isRx h =
      some (.normal (.primitive (.text x.literal.raw)),h) := by
  simp only [RegExpConstructor.select,constructor,ite_true]

def ops (x : Call) : RegExpMatchAll.Ops State :=
  RegExpMatch.operations (RegExpMatches.scope (some x.inst)) none (construct x)

structure Active where
  iter : RegExpMatchAll.Result
  clone : Call

def activate (q : RegExpMatchAll.Result) : Option Active := do
  let p ← q.matcher.pattern
  let f ← q.matcher.flags
  let r : Literal := ⟨p,f⟩
  let c ← compile r
  guard (q.request.global && c.code.global && q.request.unicode == c.full)
  return ⟨q,⟨⟨q.matcher.id,c.code⟩,r,c.full⟩⟩

structure Linked (a : Active) : Prop where
  matcher : a.clone.context.id = a.iter.matcher.id
  source : a.iter.matcher.pattern = some a.clone.literal.raw
  flags : a.iter.matcher.flags = some a.clone.literal.flags
  compiled : compile a.clone.literal = some ⟨a.clone.context.code,a.clone.full⟩
  global : a.iter.request.global = true
  repeated : a.clone.context.code.global = true
  advance : a.iter.request.unicode = a.clone.full

theorem linked (ok : activate q = some a) : a.iter = q ∧ Linked a := by
  obtain ⟨p,raw,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,flags,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨c,made,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  unfold guard at valid
  split at valid
  next yes =>
    obtain ⟨both,full⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨iter,code⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨rfl,rfl,raw,flags,made,iter,code,eq_of_beq full⟩
  next => cases valid

def start (x : Call) (h : World) (arg : Objects.Value) : Option (Active × World) := do
  if resolve h RegExpMatch.loan then
    let (.normal q,t) ← RegExpMatchAll.run (ops x) h x.self arg | none
    return (← activate q,t)
  else none

def Started (x : Call) (h : World) (arg : Objects.Value) (a : Active) (t : World) :=
  Resolved h RegExpMatch.loan ∧ RegExpMatchAll.Applied (ops x) h x.self arg (.normal a.iter,t) ∧
  Linked a

theorem started (ok : start x h arg = some (a,t)) : Started x h arg a t := by
  unfold start at ok
  split at ok
  next found =>
    obtain ⟨⟨status,u⟩,ran,tail⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | normal q =>
      obtain ⟨b,hit,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      obtain ⟨same,known⟩ := linked hit
      subst q
      exact ⟨resolved found,RegExpMatchAll.run_iff.mp ran,known⟩
    | _ => cases tail
  next => cases ok

end JsProof.Test262.RegExpTextClone
