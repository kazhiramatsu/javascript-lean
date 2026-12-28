import Test262TemplateValuesObject

/-!
Cache by parse site. Callers assign realm, compilation and
node identifiers. The shared heap gives distinct identities even to
sites in two realms. Registration preserves older objects and lookups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

namespace Template
open Objects.Arrays (maxLength)

structure Site where
  realm : Nat
  compilation : Nat
  offset : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  site : Site
  proto : ObjectId
  parts : Parts
  pointer : ObjectId
  deriving Repr, DecidableEq

abbrev Registry := List Entry

def find (k : Site) : Registry → Option Entry
  | [] => none
  | e::rest => if e.site = k then some e else find k rest

structure State where
  heap : Heap Unit
  cache : Registry := []

def start : State := {heap := ArrowBindings.initial}
abbrev base := ArrowBindings.arrayProto

def State.Valid (w : State) :=
  ∀ k e, find k w.cache = some e → e.site = k ∧ e.parts.length ≤ maxLength ∧
    Live w.heap e.proto e.pointer e.parts

theorem initial : start.Valid := by intro k e h; cases h

def State.create (w : State) (site : Site) (proto : ObjectId) (xs : Parts) :
    ObjectId × State :=
  let (i,t) := allocate proto xs w.heap
  (i,⟨t,⟨site,proto,xs,i⟩ :: w.cache⟩)

/-- A Parse Node determines both its components and the realm. A client
supplying inconsistent data for a previously registered key is rejected. -/
def request (w : State) (site : Site) (proto : ObjectId) (xs : Parts) :
    Option (ObjectId × State) := do
  guard (xs ≠ [] ∧ xs.length ≤ maxLength)
  match find site w.cache with
  | some e => do
    guard (e.proto = proto ∧ e.parts = xs)
    pure (e.pointer,w)
  | none => pure (w.create site proto xs)

inductive Request (w : State) (site : Site) (proto : ObjectId) (xs : Parts) :
    ObjectId → State → Prop where
  | hit : xs ≠ [] → xs.length ≤ maxLength →
      find site w.cache = some ⟨site,proto,xs,i⟩ → Request w site proto xs i w
  | fresh : xs ≠ [] → xs.length ≤ maxLength → find site w.cache = none →
      allocate proto xs w.heap = (i,t) →
      Request w site proto xs i ⟨t,⟨site,proto,xs,i⟩::w.cache⟩

variable {w u : State} {k : Site} {p i : ObjectId} {xs : Parts}

theorem request_iff (valid : w.Valid) :
    request w k p xs = some (i,u) ↔ Request w k p xs i u := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨ne,size⟩ := allowed bound
    split at ok
    · rename_i e seen
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have eq : e = ⟨k,p,xs,e.pointer⟩ := by
        obtain ⟨h,_⟩ := valid k e seen
        obtain ⟨proto,parts⟩ := allowed same
        rw [← h,← proto,← parts]
      exact .hit ne size (seen.trans (congrArg some eq))
    · rename_i absent
      cases hit : allocate p xs w.heap with
      | mk j t =>
        change some (w.create k p xs) = _ at ok
        rw [State.create,hit] at ok
        cases ok
        exact .fresh ne size absent hit
  · intro good
    cases good with
    | hit ne size seen =>
      refine repack (permit ⟨ne,size⟩) ?_
      rw [seen]
      exact repack (permit ⟨rfl,rfl⟩) rfl
    | fresh ne size absent made =>
      refine repack (permit ⟨ne,size⟩) ?_
      rw [absent]
      change some (w.create k p xs) = _
      rw [State.create,made]

theorem Request.recorded (step : Request w k p xs i u) :
    find k u.cache = some ⟨k,p,xs,i⟩ := by
  cases step with
  | hit _ _ seen => exact seen
  | fresh => rw [find,ite_eq_left rfl]

theorem Request.others (step : Request w k p xs i u) (other : j ≠ k) :
    find j u.cache = find j w.cache := by
  cases step with
  | hit => rfl
  | fresh => rw [find,ite_eq_right (Ne.symm other)]

theorem Request.preserves (step : Request w k p xs i u) {j o}
    (old : w.heap.node j = some o) : u.heap.node j = some o := by
  cases step with
  | hit => exact old
  | fresh _ _ _ create =>
    have built := created w.heap p xs
    rw [create] at built
    exact built.2.2.2 _ _ old

theorem Request.live (step : Request w k p xs i u) (valid : w.Valid) :
    Live u.heap p i xs := by
  cases step with
  | hit _ _ seen => exact (valid k _ seen).2.2
  | fresh _ _ _ create =>
    have built := created w.heap p xs
    rw [create] at built
    exact built.2.2.1

theorem Request.valid (step : Request w k p xs i u) (valid : w.Valid) : u.Valid := by
  intro j e record
  by_cases eq : j = k
  · subst j
    cases Option.some.inj (record.symm.trans step.recorded)
    have limit : xs.length ≤ maxLength := by cases step <;> assumption
    exact ⟨rfl,limit,step.live valid⟩
  · rw [step.others eq] at record
    obtain ⟨owner,size,live⟩ := valid j e record
    exact ⟨owner,size,step.preserves live.template,step.preserves live.spelling⟩

theorem Request.repeat (step : Request w k p xs i u) (valid : w.Valid) :
    request u k p xs = some (i,u) := by
  refine (request_iff (step.valid valid)).mpr (.hit ?_ ?_ step.recorded)
  · cases step <;> assumption
  · cases step <;> assumption

theorem Request.fresh_id (step : Request w k p xs i u) (miss : find k w.cache = none) :
    w.heap.node i = none ∧ w.heap.node (i+1) = none := by
  cases step with
  | hit _ _ seen => rw [miss] at seen; cases seen
  | fresh _ _ _ create =>
    have built := created w.heap p xs
    rw [create] at built
    exact ⟨built.1,built.2.1⟩

theorem independent {j : Site} {v : State} {oid proto : ObjectId} {ys : Parts}
    (a : Request w k p xs i u) (b : Request u j proto ys oid v) (valid : w.Valid)
    (miss : find j w.cache = none) (other : j ≠ k) :
    i ≠ oid ∧ i+1 ≠ oid+1 ∧ request v k p xs = some (i,v) := by
  have fresh := b.fresh_id ((a.others other).trans miss)
  have live := a.live valid
  refine ⟨fun eq => ?_,fun eq => ?_,?_⟩
  · have present := live.template
    rw [eq,fresh.1] at present; cases present
  · have present := live.spelling
    rw [eq,fresh.2] at present; cases present
  · refine (request_iff (b.valid (a.valid valid))).mpr (.hit ?_ ?_ ?_)
    · cases a <;> assumption
    · cases a <;> assumption
    · rw [b.others (Ne.symm other),a.recorded]

end Template

end JsProof.Test262.TemplateValues
