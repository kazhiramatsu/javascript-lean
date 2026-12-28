import Test262RegExpSplitSpeciesInput

/-! Set up an ordinary borrowed operand or a literal with a holder
created on the right hand side or in an earlier declaration. The holder
location survives repeated mutations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitSpecies
open Objects
open StringScripts (World proto getter)
open RegExpParts (Literal)
open RegExpSplitSite (Place onReceiver onHolder assign assigned write wrote)
open RegExpMatchReject (put written)
open RegExpSplitRealm (holder)
open SpeciesConstructor (ctorKey)

inductive Source where
  | ordinary
  | literal (pat : Literal) (named : Option Bool)
  deriving Lean.ToExpr

structure Site where
  id : ObjectId
  pat : Option Literal
  place : Place

def ordinary := proto 0 [(Strings.Protocol.flags,.fresh (.primitive (.text [])))]

def begin : Source → Option (Site × World)
  | .ordinary =>
    let (i,t) := initial.allocate ordinary
    some (⟨i,none,onReceiver i⟩,t)
  | .literal p none =>
    let (c,t) := RegExpCursor.create p.parsed initial
    some (⟨c.id,some p,onReceiver c.id⟩,t)
  | .literal p (some false) => do
    let (c,t) := RegExpCursor.create p.parsed initial
    let (fn,u) ← assign c.id t
    return (⟨c.id,some p,onHolder c.id fn false⟩,u)
  | .literal p (some true) => do
    let (fn,t) := holder initial
    let (c,u) := RegExpCursor.create p.parsed t
    let w ← put u c.id ctorKey (.object fn)
    return (⟨c.id,some p,onHolder c.id fn true⟩,w)

inductive Began : Source → Site → World → Prop where
  | ordinary : initial.allocate ordinary = (i,t) →
      Began .ordinary ⟨i,none,onReceiver i⟩ t
  | literal {p : Literal} : RegExpCursor.create p.parsed initial = (c,t) →
      Began (.literal p none) ⟨c.id,some p,onReceiver c.id⟩ t
  | inline {p : Literal} : RegExpCursor.create p.parsed initial = (c,t) → holder t = (fn,u) →
      Objects.Set getter u c.id ctorKey (.object fn) (.object c.id) 3 (.normal true,w) →
      Began (.literal p (some false)) ⟨c.id,some p,onHolder c.id fn false⟩ w
  | named {p : Literal} : holder initial = (fn,t) → RegExpCursor.create p.parsed t = (c,u) →
      Objects.Set getter u c.id ctorKey (.object fn) (.object c.id) 3 (.normal true,w) →
      Began (.literal p (some true)) ⟨c.id,some p,onHolder c.id fn true⟩ w

theorem began (ok : begin src = some (s,t)) : Began src s t := by
  cases src with
  | ordinary => cases ok;exact .ordinary rfl
  | literal p named =>
    cases named with
    | none => cases ok;exact .literal rfl
    | some b =>
      cases b
      · rw [begin] at ok
        dsimp only at ok
        obtain ⟨⟨fn,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨w,made,set⟩ := assigned hit
        cases rest
        exact .inline rfl made set
      · rw [begin] at ok
        dsimp only at ok
        obtain ⟨w,set,rest⟩ := Assign.bind_some_iff.mp ok
        cases rest
        exact .named rfl rfl (written set)

def change (s : Site) (m : Mark) (h : World) : Option Input → Option (Mark × World)
  | none => some (m,h)
  | some v => write s.place h (input v)

inductive Changed (s : Site) (m : Mark) (h : World) : Option Input → Mark → World → Prop where
  | idle : Changed s m h none m h
  | replace : RegExpMatch.Resolved h s.place.path →
      InputRead h x v n t →
      Objects.Set getter t s.place.owner s.place.key v (.object s.place.owner) 3 (.normal true,u) →
      Changed s m h (some x) n u

theorem changed (ok : change s m h arg = some (n,t)) : Changed s m h arg n t := by
  cases arg with
  | none => cases ok;exact .idle
  | some x =>
    rw [change] at ok
    obtain ⟨found,v,u,read,set⟩ := wrote ok
    exact .replace found (read_input read) set

end JsProof.Test262.RegExpSplitSpecies
