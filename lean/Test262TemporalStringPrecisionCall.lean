import Test262TemporalStringPrecisionSettings

/-!
A single call reuses its bound receiver. It resolves toString before
allocating the object or function argument, observes each option Get,
and returns exactly the checked UTF-16 output to the fresh binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.StringPrecision (Setting annotation printValue Printed)
open TemporalInvalid (Realm Site Ready Live)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalLex (Reader take word string endTest)

structure Query where
  name : String
  bag : Bag
  expected : Text
  deriving Lean.ToExpr

structure Program where
  receiver : String
  input : Input
  steps : List Query
  deriving Lean.ToExpr

def site (f : Family) : Site := ⟨f,.stringify⟩

def Query.test (v : Payload) (q : Query) : Bool :=
  q.bag.supplied && (settings v.family q.bag).any (fun cfg => printValue cfg v q.expected)

def check (p : Program) :=
  p.input.evaluate.any (fun v => p.steps.all (Query.test v))

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {b : Bag}
  {i j fn : ObjectId} {cfg : Setting} {v : Payload}
variable {q : Query}

def Bound (strict : Bool) (name : String) (result : V) :=
  ∀ global, ∃ (s t : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) (key name) .constant = some s ∧
    s.read (.script strict) (key name) = none ∧ s.initialize (key name) result = some t ∧
    t.read (.script strict) (key name) = some result ∧ t.target = global

theorem bound (strict : Bool) (name : String) (result : V) : Bound strict name result := by
  intro global
  let s := (TopLevel.Env.mk global []).push (key name) ⟨none,false⟩
  let t := s.push (key name) ⟨some result,false⟩
  refine ⟨s,t,rfl,?_,TopLevel.initialize_head _ _ _ _,?_,rfl⟩
  · rw [TopLevel.read_head]
  · rw [TopLevel.read_head]

structure Saved (r : Realm) (w : World S) (v : Payload) (i : ObjectId) : Prop where
  ready : Ready r w v.family i
  content : w.internal i = some v

theorem Saved.keep (s : Saved r w v i) (ext : w.extendsHeap t) : Saved r t v i := by
  obtain ⟨_,_,_,_,node⟩ := s.ready
  exact ⟨s.ready.preserved ext,(ext.2 _ _ node).2.trans s.content⟩

def render (w : World S) (v : Payload) (j : ObjectId) (q : Query)
    (i : ObjectId) (args : List V) (h : Heap S) : Option (Outcome S V) :=
  match args,w.internal i with
  | [.object id],some value =>
    if id = j ∧ value.family = v.family then
      match settings value.family q.bag with
      | some cfg =>
        if printValue cfg value q.expected then some (.normal (TemporalInvalid.text q.expected),h)
        else none
      | none => none
    else none
  | _,_ => none

structure Observed (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (w : World S) (q : Query) (j : ObjectId) (t : World S) : Prop where
  method : ∀ op, Get op w.heap i (key "toString") (.object i) 2 (.normal (.object r.fn),w.heap)
  callable : r.calls r.fn = true
  receiver : Saved r t v i
  supplied : q.bag.supplied = true
  absent : w.heap.node j = none
  position : j = w.heap.nodes.length
  argument : t = w.push (q.bag.object r fn) none
  reads : ∃ cfg, Resolved t j v.family q.bag cfg ∧ Printed cfg v q.expected
  result : enter t.slots (.require v.family) (.object i) [.object j] t.heap (render t v j q)
    = some (.normal (TemporalInvalid.text q.expected),t.heap)
  constant : Bound strict q.name (TemporalInvalid.text q.expected)

theorem call (strict : Bool) (live : Live r (site v.family) w) (clean : Pristine r fn w)
    (saved : Saved r w v i) (ok : q.test v = true) :
    ∃ j t, Observed strict r fn v i w q j t ∧ w.extendsHeap t := by
  obtain ⟨given,passed⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : settings v.family q.bag with
  | none => rw [eq] at passed; cases passed
  | some cfg =>
    rw [eq] at passed
    have yes : printValue cfg v q.expected = true := passed
    let o := q.bag.object r fn
    obtain ⟨fresh,node,_,ext⟩ := World.push_state w o none
    have next := saved.keep ext
    have args := resolved (TemporalPrecision.visible (clean.more ext) (b := q.bag) node) eq
    refine ⟨_,_,⟨saved.ready.method live rfl,live.callable,next,given,fresh,rfl,rfl,
      ⟨cfg,args,StringPrecision.printed yes⟩,?_,bound _ _ _⟩,ext⟩
    rw [accepted next.ready.branded]
    unfold render
    rw [next.content]
    dsimp only
    rw [ite_eq_left (And.intro rfl rfl),eq]
    dsimp only
    rw [ite_eq_left yes]

end JsProof.Test262.TemporalStringPrecision
