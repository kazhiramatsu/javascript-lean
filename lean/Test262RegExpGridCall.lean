import Test262RegExpLegacyNamesCode
import ObjectStringPlus

/-! Test262 assertions with either a direct literal or new RegExp(s).
The argument and optional message are evaluated at different points.
A joined expression reads an actual global var and uses JavaScript +
on the primitive operands. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGrid
open Objects
open Values (Text)
open StringScripts (World operations getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpLegacyNames (compile layout)
open RegExpNameMatch (library)
open RegExpNameCreate (Source Created create created)
open RegExpCursor (Method)
open RegExpTemplate (text)

inductive Term where
  | fixed (s : Text)
  | add (lhs : Text) (name : String) (rhs : Option Text)
  deriving Lean.ToExpr

def suffix (h : World) (s : Text) : Option Text → Option (Text × World)
  | none => some (s,h)
  | some v => Strings.Plus.add operations h s (text v)

inductive Suffix (h : World) (s : Text) : Option Text → Text → World → Prop where
  | absent : Suffix h s none s h
  | plus : Strings.Plus.Adds operations h s (text v) z t → Suffix h s (some v) z t

theorem suffixed (ok : suffix h s opt = some (z,t)) : Suffix h s opt z t := by
  cases opt with
  | none => cases ok;exact .absent
  | some => exact .plus (Strings.Plus.add_iff.mp ok)

def value (h : World) : Term → Option (Text × World)
  | .fixed s => if Strings.allowed s then some (s,h) else none
  | .add a name b => do
    let (v,u) ← StringMutation.read h globalId (key name)
    let (q,w) ← Strings.Plus.add operations u a v
    suffix w q b

inductive Evaluated (h : World) : Term → Text → World → Prop where
  | fixed : Text.Representable s → Evaluated h (.fixed s) s h
  | add : Get getter h globalId (key name) (.object globalId) 3 (.normal v,u) →
      Strings.Plus.Adds operations u a v q w → Suffix w q b s t →
      Evaluated h (.add a name b) s t

theorem evaluated (ok : value h e = some (s,t)) : Evaluated h e s t := by
  cases e with
  | fixed a =>
    rw [value] at ok
    split at ok
    next valid => cases ok;exact .fixed (Strings.allowed_iff.mp valid)
    next => cases ok
  | add =>
    obtain ⟨⟨v,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨q,w⟩,add,finish⟩ := Assign.bind_some_iff.mp rest
    exact .add (StringMutation.read_iff.mp read) (Strings.Plus.add_iff.mp add) (suffixed finish)

structure Call where
  literal : Bool
  pattern : Text
  argument : Term
  message : Option Term
  positive : Bool
  deriving Lean.ToExpr

def Call.source (r : Call) : Source :=
  ⟨r.literal,⟨r.pattern,if r.literal then some [] else none⟩⟩

def report (h : World) : Option Term → Option World
  | none => some h
  | some e => do return (← value h e).2

inductive Reported (h : World) : Option Term → World → Prop where
  | absent : Reported h none h
  | message : Evaluated h e s t → Reported h (some e) t

theorem reported (ok : report h m = some t) : Reported h m t := by
  cases m with
  | none => cases ok;exact .absent
  | some e =>
    obtain ⟨⟨s,u⟩,ev,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .message (evaluated ev)

def attempt (h : World) (r : Call) : Option World := do
  let p ← compile r.pattern []
  let (x,u) ← create layout r.source h
  if (Method.test.lookup x.id).check u then
    let (s,v) ← value u r.argument
    let (.normal b,w) ← RegExpUnit.test (library x p).exec v (.object x.id) (text s) | none
    let t ← report w r.message
    if b = r.positive then return t else none
  else none

def Attempted (h : World) (r : Call) (t : World) :=
  ∃ p x u s v w, compile r.pattern [] = some p ∧ Created layout r.source h x u ∧
    x.pattern = p.layout ∧ (Method.test.lookup x.id).Read u ∧ Evaluated u r.argument s v ∧
    RegExpUnit.test (library x p).exec v (.object x.id) (text s) = some (.normal r.positive,w) ∧
    Reported w r.message t

theorem attempted (ok : attempt h r = some t) : Attempted h r t := by
  obtain ⟨p,parsed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,new,rest⟩ := Assign.bind_some_iff.mp rest
  have fresh := created new
  have linked : layout r.pattern [] = some x.pattern := by
    have yes := fresh.code
    cases r with
    | mk literal => cases literal <;> exact yes
  rw [layout,parsed] at linked
  dsimp only at rest
  split at rest
  next method =>
    obtain ⟨⟨s,v⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨result,w⟩,run,rest⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | typeError | throwValue => cases rest
    | normal b =>
      obtain ⟨z,msg,last⟩ := Assign.bind_some_iff.mp rest
      split at last
      next eq =>
        cases last
        subst b
        exact ⟨p,x,u,s,v,w,parsed,fresh,(Option.some.inj linked).symm,
          RegExpMatch.Lookup.read method,evaluated arg,run,reported msg⟩
      next => cases last
  next => cases rest

def calls : World → List Call → Option World
  | h,[] => some h
  | h,r :: rs => do calls (← attempt h r) rs

inductive Called : World → List Call → World → Prop where
  | done : Called x [] x
  | next : Attempted x r y → Called y rs z → Called x (r::rs) z

theorem called (ok : calls x rs = some z) : Called x rs z := by
  induction rs generalizing x with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨y,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (attempted head) (ih rest)

end JsProof.Test262.RegExpGrid
