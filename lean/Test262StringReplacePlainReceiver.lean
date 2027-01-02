import Test262StringPatternDirect
import Test262StringPatternOrder
import Test262StringPatternBorrowInput

/-! The receiver may be constructed by a conversion, an immediate
return, or a method borrow by an ordinary Boolean wrapper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)

inductive Subject where
  | literal (s : Text)
  | returned (s : Text)
  | convert (d : Datum) (boxed : Bool)
  | ordinary (m : StringPatternPair.Method) (boxed : Bool)
  | borrowed
  deriving Lean.ToExpr

def string (h : World) (x : Objects.Value) (b : Bool) : Option (Frame × World) := do
  guard (RegExpMatch.resolve h [StringPattern.stringBinding])
  let (.normal s,t) ← Strings.toText operations h x | none
  let (v,u) ← StringPatternPair.finish t s b
  return (receiver v,u)

def Stringified (h : World) (x : Objects.Value) (b : Bool) (f : Frame) (u : World) :=
  RegExpMatch.Resolved h [StringPattern.stringBinding] ∧ ∃ s t v,
    StringPattern.Converted h x s t ∧ StringPatternPair.Finished t s b v u ∧ f = receiver v

theorem stringified (ok : string h x b = some (f,u)) : Stringified h x b f u := by
  obtain ⟨_,bound,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,cast,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal s =>
    obtain ⟨⟨v,w⟩,endValue,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨RegExpMatch.resolved (GeneratorMeta.guarded bound),s,t,v,
      Strings.coerce_iff.mp cast,StringPatternPair.finished endValue,rfl⟩
  | _ => cases rest

def body (d : Datum) : StringScripts.Body := ⟨none,.give (.atom (.datum d))⟩

def immediate (h : World) (d : Datum) : Objects.Value × World := (.primitive d,
  (h.allocate StringPatternPair.closure).2)

def ReturnedSlot (h : World) (d : Datum) (v : Objects.Value) (t : World) :=
  ∃ i, h.node i = none ∧ t.node i = some StringPatternPair.closure ∧
    StringScripts.invoke (body d) t = some (.normal v,t)

-- Preserve the complete state produced by allocating the invoked
-- function, including each receiver's internal primitive value.
def Immediate (h : World) (d : Datum) (v : Objects.Value) (t : World) :=
  immediate h d = (v,t) ∧ ReturnedSlot h d v t

theorem returned (h : World) (d : Datum) :
    Immediate h d (immediate h d).1 (immediate h d).2 :=
  ⟨rfl,_,h.allocate_fresh StringPatternPair.closure,h.node_allocate StringPatternPair.closure,rfl⟩

def receive (h : World) : Subject → Option (Frame × World)
  | .literal s => some (receiver (.primitive (.text s)),h)
  | .returned s =>
    let (v,t) := immediate h (.text s)
    some (receiver v,t)
  | .convert d b => string h (.primitive d) b
  | .ordinary m b => do
    let (x,t) ← StringScripts.evaluate m.object h
    string t x b
  | .borrowed => do
    guard (RegExpMatch.resolve h (StringPatternBorrow.Box.reads .boolean))
    let (.object i,t) ← StringScripts.simple (.boxed (.datum (.flag false))) h | none
    let u ← StringPatternBorrow.install t i .replace
    return (⟨.object i,i,none⟩,u)

inductive Received (h : World) : Subject → Frame → World → Prop where
  | literal : Received h (.literal s) (receiver (.primitive (.text s))) h
  | returned : Immediate h (.text s) v t → Received h (.returned s) (receiver v) t
  | convert : Stringified h (.primitive d) b f t → Received h (.convert d b) f t
  | ordinary {m : StringPatternPair.Method} : StringScripts.evaluate m.object h = some (x,t) →
      Stringified t x b f u → Received h (.ordinary m b) f u
  | borrowed : RegExpMatch.Resolved h (StringPatternBorrow.Box.reads .boolean) →
      StringScripts.simple (.boxed (.datum (.flag false))) h = some (.object i,t) →
      StringPatternBorrow.Installed t i .replace u →
      Received h .borrowed ⟨.object i,i,none⟩ u

theorem received (ok : receive h a = some (f,u)) : Received h a f u := by
  cases a with
  | literal => cases ok; exact .literal
  | returned s => cases ok; exact .returned (returned h (.text s))
  | convert => exact .convert (stringified ok)
  | ordinary =>
    obtain ⟨⟨x,t⟩,obj,rest⟩ := Assign.bind_some_iff.mp ok
    exact .ordinary obj (stringified rest)
  | borrowed =>
    obtain ⟨_,look,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    cases v with
    | object =>
      obtain ⟨_,saved,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .borrowed (RegExpMatch.resolved (GeneratorMeta.guarded look)) made
        (StringPatternBorrow.installed saved)
    | _ => cases rest

end JsProof.Test262.StringReplacePlain
