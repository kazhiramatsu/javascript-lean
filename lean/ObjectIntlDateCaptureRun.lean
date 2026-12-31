import ObjectIntlDateCaptureRead
import ObjectIntlDateCaptureBound
import ObjectDateCanonical

/-!
The detached-method test uses the same Date objects twice. The clock is
universally quantified. The exotic field test relies on an English pattern
selecting month-long and day-numeric. The output strings are arbitrary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCapture
open Values (Text)
open Dates (Epoch)
open Options (ascii field names)
open DatePrimitive (millis Built)

inductive Bag where
  | omitted | clock | fields
  deriving Repr, Lean.ToExpr

def Bag.entries : Bag → Digits.Access.Entries
  | .omitted => []
  | .clock => [("hour12",.primitive (.flag false))]
  | .fields => [("month",string (ascii "long")),("day",string (ascii "numeric")),
      ("hour",string (ascii "2-digit")),("minute",string (ascii "2-digit"))]

abbrev Locale := Option Text
def languages : List Locale := [none,some (ascii "de"),some (ascii "th-u-ca-gregory-nu-thai"),
  some (ascii "en"),some (ascii "ja-u-ca-japanese"),some (ascii "ar-u-ca-islamicc-nu-arab")]

def valid (n : Int) := (Epoch.finite n).Valid

inductive DatesEqual (render : Renderer) (u : Bound.State) (f owner : ObjectId)
    (codec : Strings.Codec) (p : ObjectId) : List Int → Prop where
  | done : DatesEqual render u f owner codec p []
  | next : invoke render u f (.object owner) ms codec p = some result →
      invoke render u f .undef ms codec p = some result →
      DatesEqual render u f owner codec p tail →
      DatesEqual render u f owner codec p (ms::tail)

def Same (xs : List Int) : Prop := ∀ proto fn h,
  let (owner,t) := Bound.create .date proto h
  ∀ mode fallback, ∃ f u,
    Bound.getter .date fn mode fallback (.object owner) t = (.normal (.object f),u) ∧
    t.node f = none ∧ u.extra.captures f = some (.date,owner) ∧
    (∀ b g, Bound.getter .date fn b g (.object owner) u = (.normal (.object f),u)) ∧
    ∀ render codec p, DatesEqual render u f owner codec p xs

theorem same3 {x y z} (a : valid x) (b : valid y) (c : valid z) : Same [x,y,z] := by
  intro proto fn h
  dsimp only
  intro mode fallback
  obtain ⟨f,u,grab,n,cap,hold,_,equal⟩ := (shared proto fn h).2 mode fallback
  refine ⟨f,u,grab,n,cap,hold,?_⟩
  intro render codec p
  obtain ⟨_,l1,r1⟩ := equal render _ a codec p
  obtain ⟨_,l2,r2⟩ := equal render _ b codec p
  obtain ⟨_,l3,r3⟩ := equal render _ c codec p
  exact .next l1 r1 (.next l2 r2 (.next l3 r3 .done))

def accepted (s : Text) : Bool :=
  match Dates.Canonical.parse s with
  | some (.finite _) => true
  | _ => false

def Matrix (iso : Text) : Prop :=
  ∃ ms, Dates.Canonical.Parsed iso (.finite ms) ∧
    Dates.Construct (.millis 0) (.finite 0) ∧
    ∀ now, valid now → ∀ _l ∈ languages, ∀ b ∈ [Bag.omitted,.clock,.fields],
      DateAccess.Visited b.entries ∧ Same [now,0,ms]

theorem matrix {s} (ok : accepted s = true) : Matrix s := by
  rw [accepted] at ok
  split at ok
  next ms h =>
    have d := Dates.Canonical.parsed h
    exact ⟨ms,d,(Dates.construct (x:=.millis 0) (e:=.finite 0) rfl).1,
      fun _ good _ _ _ _ => ⟨DateAccess.visited _,same3 good ⟨by decide,by decide⟩ d.valid⟩⟩
  next => cases ok

def english : Request := ⟨ascii "long",ascii "numeric"⟩

def criterion (date : Dates.Parts) (base label parent hidden : Request) :=
  DatePrimitive.supported date && decide (base = english) &&
    decide (label = base) && decide (parent = base) && decide (hidden = base)

structure Exotic (date : Dates.Parts) (base label parent hidden : Request) : Prop where
  built : Built date
  read : ∀ call, Walk call base .literal (names .dateTime) ∧
    Walk call parent .inherited (names .dateTime) ∧ Walk call hidden .hidden (names .dateTime)
  verified : base = english ∧ parent = base ∧ hidden = base
  fields : ∀ (resolve : Request → Request), resolve english = english →
    ∀ q ∈ [parent,hidden], ∀ call,
      Get call (data (resolve q) .literal) 1 (field "month") (.object 1) 3
        (.normal (string label.month),data (resolve q) .literal) ∧
      Get call (data (resolve q) .literal) 1 (field "day") (.object 1) 3
        (.normal (string label.day),data (resolve q) .literal)
  format : ∀ (render : Request → Int → Text), ∀ q ∈ [parent,hidden],
    render q (millis date) = render base (millis date)
  capture : ∀ proto fn h, Shared proto fn h

theorem exotic {date base label parent hidden}
    (yes : criterion date base label parent hidden = true) :
    Exotic date base label parent hidden := by
  rw [criterion,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨ok,x⟩,y⟩,z⟩,w⟩ := yes
  have x := of_decide_eq_true x
  have y := of_decide_eq_true y
  have z := of_decide_eq_true z
  have w := of_decide_eq_true w
  subst label parent hidden base
  refine ⟨DatePrimitive.built ok,fun _ => ⟨walk ..,walk ..,walk ..⟩,⟨rfl,rfl,rfl⟩,?_,?_,shared⟩
  · intro resolve host q mem call
    have h : q = english := by
      cases mem with
      | head => rfl
      | tail _ e =>
        cases e with
        | head => rfl
        | tail _ bad => cases bad
    rw [h,host]
    exact observed ..
  · intro render q mem
    cases mem with
    | head => rfl
    | tail _ e =>
      cases e with
      | head => rfl
      | tail _ bad => cases bad

end JsProof.Objects.Intl.DateCapture
