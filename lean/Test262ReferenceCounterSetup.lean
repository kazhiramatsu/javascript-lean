import Test262ReferenceCounterUpdate

/-!
Creation of an ordinary closure, its constructor prototype and the writable slot holding the function. A var binding has a nonconfigurable global property. A fresh assignment on the global object creates a configurable property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ReferenceUpdate (lexical op)
open Compound.ArithmeticNumber (sum)
open FunctionReturn (enter Frame)
open ArrayCallback (bindThis BindsThis bindThis_iff)

inductive Site where
  | literal | member | declared | assigned
  deriving Lean.ToExpr, DecidableEq

def Site.counter : Site → String
  | .literal | .declared => "count"
  | .member => "position"
  | .assigned => "__count"

def Site.owner : Site → Option String
  | .literal => some "testScreen"
  | .member => some "seat"
  | _ => none

def Site.method : Site → String
  | .literal => "touch"
  | .member => "move"
  | .declared => "knock"
  | .assigned => "beep"

def Site.inferred : Site → String
  | .literal => "touch"
  | .declared => "knock"
  | _ => ""

def Site.declarations : Site → List String
  | .literal => ["testScreen"]
  | .member => ["seat"]
  | .declared => ["count","knock"]
  | .assigned => ["__count"]

inductive Program where
  | counter (s : Site) (first second : Nat)
  | parameters (expected : Nat)
  deriving Lean.ToExpr, DecidableEq

/-- The environment pointer of each new closure denotes the same global record.
Neither body declares parameters or references local variables. -/
structure Closure where
  id : ObjectId
  name : String
  captured : String
  strict : Bool

def Closure.object (f : Closure) := fn 3 f.name 0 [link (f.id - 1) true]

def create (strict : Bool) (s : Site) (h : World) : Closure × World :=
  let proto := h.nodes.length
  let i := proto+1
  let (_,t) := h.allocate {ordinary with properties := [hidden "constructor" (.object i) true]}
  let f : Closure := ⟨i,s.inferred,s.counter,strict⟩
  (f,(t.allocate f.object).2)

def prepare (strict : Bool) (s : Site) : Option (Closure × World) := do
  let h := start s.declarations
  let h ← if s.owner.isSome then write h 0 (key s.counter) (num 0)
    else put s.counter (constant (num 0)) h strict
  match s with
  | .literal =>
    let (base,t) := h.allocate ordinary
    let (f,t) := create strict s t
    let t := t.setNode base (ordinary.put (key s.method) (.fresh (.object f.id)))
    pure (f,← put "testScreen" (constant (.object base)) t strict)
  | .member =>
    let (base,t) := h.allocate ordinary
    let t ← put "seat" (constant (.object base)) t strict
    let (.object dest,t) ← read "seat" strict t | none
    let (f,t) := create strict s t
    pure (f,← write t dest (key s.method) (.object f.id))
  | .declared =>
    let (f,t) := create strict s h
    pure (f,← put s.method (constant (.object f.id)) t strict)
  | .assigned =>
    let (f,t) := create strict s h
    pure (f,← write t 0 (key s.method) (.object f.id))

/-- The first call is dotted for an object-local method and bare for a global
binding. The second call uses a bracket reference, including this[method] for
the global case. -/
def target (strict : Bool) (s : Site) (second : Bool) (h : World) :
    Option (V × V × World) := do
  match s.owner with
  | some x =>
    let (.object base,t) ← read x strict h | none
    let (method,t) ← get t base (key s.method)
    pure (method,.object base,t)
  | none =>
    if second then
      let (method,t) ← get h 0 (key s.method)
      pure (method,.object 0,t)
    else
      let (method,t) ← read s.method strict h
      pure (method,.undef,t)

def Target (strict : Bool) (s : Site) (second : Bool) (h : World) (method self : V)
    (t : World) : Prop :=
  match s.owner with
  | some x => ∃ base w, read x strict h = some (.object base,w) ∧
      ReferenceFields.CheckedGet w base (key s.method) method t ∧ self = .object base
  | none => if second then ReferenceFields.CheckedGet h 0 (key s.method) method t ∧
              self = .object 0
            else read s.method strict h = some (method,t) ∧ self = .undef

theorem target_iff {strict s second h method self t} :
    target strict s second h = some (method,self,t) ↔ Target strict s second h method self t := by
  unfold target Target
  cases s.owner with
  | some x =>
    constructor
    · intro ok
      obtain ⟨⟨v,w⟩,owner,ok⟩ := unpack ok
      cases v with
      | object base =>
        obtain ⟨⟨m,u⟩,got,ok⟩ := unpack ok
        cases ok
        exact ⟨base,w,owner,ReferenceFields.get_iff.mp got,rfl⟩
      | _ => cases ok
    · rintro ⟨base,w,owner,got,rfl⟩
      exact repack owner (repack (ReferenceFields.get_iff.mpr got) rfl)
  | none =>
    cases second
    · constructor
      · intro ok
        obtain ⟨⟨v,w⟩,got,ok⟩ := unpack ok
        cases ok
        exact ⟨got,rfl⟩
      · rintro ⟨got,rfl⟩
        exact repack got rfl
    · constructor
      · intro ok
        obtain ⟨⟨v,w⟩,got,ok⟩ := unpack ok
        cases ok
        exact ⟨ReferenceFields.get_iff.mp got,rfl⟩
      · rintro ⟨got,rfl⟩
        exact repack (ReferenceFields.get_iff.mpr got) rfl

end JsProof.Test262.ReferenceCounter
