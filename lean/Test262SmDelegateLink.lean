import Test262YieldDelegateRules

/-!
Synchronous delegation against an iterator providing one result per request. Trace records include method receivers and exactly one argument even on initial entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open YieldDelegate
open Values (Text)

/-- Structural view of a plain iterator result. Missing done is an absent key. -/
structure Shape where
  value : Option Nat
  done : Option Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def Shape.finished (a : Shape) := a.done.getD false
def Shape.data (a : Shape) : V :=
  match a.value with
  | none => .undef
  | some n => .primitive (.number (.ofNat n))
def Shape.bit (a : Shape) : V :=
  match a.done with
  | none => .undef
  | some b => .primitive (.flag b)

/-- Local projection of @@iterator and next. The empty forwarding proxy
    uses its proxy identity as receiver of both method calls. -/
inductive Route where
  | separate | direct | proxy
  deriving DecidableEq, Lean.ToExpr

def Route.iterator : Route → ObjectId
  | .separate => 1
  | .direct | .proxy => 0

def Route.record (r : Route) : Record := ⟨r.iterator,.object 3⟩

def Route.start (r : Route) (first : Bool) : Phase :=
  if first then .method 0 else resume r.record ⟨.next,.undef⟩

/-- Objects 0..3 denote the iterable, separate iterator (if any), iterator
    function, and next. Result objects start at 4. Indexes are relative
    to one delegation edge. No source uses a non-undefined sent value. -/
def supply (r : Route) (offset : Nat) (a : Shape) : Host Unit
  | _,.get 0 .iterator => some (.ok (.object 2),())
  | _,.call .iterator 0 (.object 2) [] => some (.ok (.object r.iterator),())
  | _,.get i .next => if i = r.iterator then some (.ok (.object 3),()) else none
  | _,.call (.method .next) i (.object 3) [.primitive .undef] =>
    if i = r.iterator then some (.ok (.object (offset+4)),()) else none
  | _,.get i .done => if i = offset+4 then some (.ok a.bit,()) else none
  | _,.get i .value => if i = offset+4 then some (.ok a.data,()) else none
  | _,_ => none

def acquired (r : Route) : List Event :=
  [⟨.get 0 .iterator,.ok (.object 2)⟩,
   ⟨.call .iterator 0 (.object 2) [],.ok (.object r.iterator)⟩,
   ⟨.get r.iterator .next,.ok (.object 3)⟩]

def queried (r : Route) (offset : Nat) (a : Shape) : List Event :=
  [⟨.call (.method .next) r.iterator (.object 3) [.undef],.ok (.object (offset+4))⟩,
   ⟨.get (offset+4) .done,.ok a.bit⟩] ++
    if a.finished then [⟨.get (offset+4) .value,.ok a.data⟩] else []

def receipt (r : Route) (first : Bool) (offset : Nat) (a : Shape) : Receipt Unit :=
  ⟨if a.finished then .normal a.data else .yield r.record (offset+4),(),
   (if first then acquired r else []) ++ queried r offset a⟩

theorem supplied (r : Route) (first : Bool) (offset : Nat) (a : Shape) :
    Trace (supply r offset a) () (r.start first) (receipt r first offset a) := by
  have getDone : supply r offset a () (.get (offset+4) .done) =
      some (.ok a.bit,()) := by rw [supply,ite_eq_left rfl]
  have getValue : supply r offset a () (.get (offset+4) .value) =
      some (.ok a.data,()) := by rw [supply,ite_eq_left rfl]
  have callNext : supply r offset a ()
      (.call (.method .next) r.iterator (.object 3) [.primitive .undef]) =
      some (.ok (.object (offset+4)),()) := by rw [supply,ite_eq_left rfl]
  have last : Trace (supply r offset a) () (.complete r.record .next (offset+4))
      ⟨(receipt r false offset a).outcome,(),(queried r offset a).tail⟩ := by
    obtain ⟨v,d⟩ := a
    cases d with
    | none => exact .stop getDone rfl
    | some b =>
      cases b with
      | false => exact .stop getDone rfl
      | true =>
        have value : Trace (supply r offset ⟨v,some true⟩) () (.value .next (offset+4))
            ⟨.normal (Shape.data ⟨v,some true⟩),(),
             [⟨.get (offset+4) .value,.ok (Shape.data ⟨v,some true⟩)⟩]⟩ := .stop getValue rfl
        exact .step getDone rfl value
  have called : Trace (supply r offset a) () (r.start false) (receipt r false offset a) :=
    .step callNext rfl last
  cases first with
  | false => exact called
  | true =>
    have next : supply r offset a () (.get r.iterator .next) =
        some (.ok (.object 3),()) := by rw [supply,ite_eq_left rfl]
    have cap := Trace.step (p := .capture r.iterator) next rfl called
    have get := Trace.step (p := .acquire 0 (.object 2))
        (show supply r offset a () (.call .iterator 0 (.object 2) []) =
          some (.ok (.object r.iterator),()) from rfl) rfl cap
    exact .step (answer := .ok (.object 2)) rfl rfl get

theorem forwarded {a : Shape} (r : Route) (first : Bool) (offset : Nat)
    (active : a.finished = false) :
    (receipt r first offset a).outcome = .yield r.record (offset+4) ∧
    queried r offset a =
      [⟨.call (.method .next) r.iterator (.object 3) [.undef],.ok (.object (offset+4))⟩,
       ⟨.get (offset+4) .done,.ok a.bit⟩] := by
  rw [receipt,queried,active];exact ⟨rfl,rfl⟩

theorem finished {a : Shape} (r : Route) (first : Bool) (offset : Nat)
    (done : a.finished = true) :
    (receipt r first offset a).outcome = .normal a.data ∧
    queried r offset a =
      [⟨.call (.method .next) r.iterator (.object 3) [.undef],.ok (.object (offset+4))⟩,
       ⟨.get (offset+4) .done,.ok a.bit⟩,⟨.get (offset+4) .value,.ok a.data⟩] := by
  rw [receipt,queried,done];exact ⟨rfl,rfl⟩

end JsProof.Test262.SmDelegate
