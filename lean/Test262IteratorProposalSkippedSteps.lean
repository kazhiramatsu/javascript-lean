import Test262IteratorProposalSkippedRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSkipped
open Objects
open IteratorProposalGenerator (Memory Cell rangeId)
open IteratorProposal (Method)
open IteratorPlan (static_get)
open Iteration.Proposal (Fault validate Started start_iff)
open GeneratorMeta (key V guarded)

def Lookup (r : Receiver) (h : Memory) :=
  ∀ op : Calls Cell, Get op h r.self (key "includes") (.object r.self) h.nodes.length
    (.normal (.object Method.includes.id),h)

def Recognizes : Fault → Iteration.Guard.Prepared Cell → Prop
  | .typeError,(.typeError,_) => True
  | .rangeError,(.throwValue (.object i),h) =>
    ∀ op : Calls Cell, Get op h i (key "constructor") (.object i) h.nodes.length
      (.normal (.object rangeId),h)
  | _,_ => False

theorem recognized {e result} (ok : recognizes e result = true) : Recognizes e result := by
  obtain ⟨status,h⟩ := result
  cases e with
  | typeError => cases status <;> first | exact True.intro | cases ok
  | rangeError =>
    cases status with
    | throwValue v => cases v <;> first | cases ok | exact static_get (of_decide_eq_true ok)
    | _ => cases ok

def Invoked (r : Receiver) (h : Memory) (x arg : V) (claim : Claim) (t : Memory) :=
  validate (.includes x arg) = .reject claim.fault ∧
  ∃ status, Started (context r) h (.includes x arg) (.object r.self) (status,t) ∧
    Recognizes claim.fault (status,t) ∧
    t.extra.invalid = false ∧ t.extra.converted = false ∧
    t.extra.closed = 1 ∧ claim.closed = true

theorem invoked {r h x arg claim t} (ok : invoke r h x arg claim = some t) :
    Invoked r h x arg claim t := by
  unfold invoke at ok
  obtain ⟨_,bad,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨status,u⟩,started,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨of_decide_eq_true (guarded bad),status,start_iff.mp started,
    recognized (guarded found),of_decide_eq_true (guarded read)⟩

def Wrapped (claim : Claim) (h : Memory) (q : Call) (z : Memory) :=
  ∃ v t r u x, eval h q.argument = some (v,t) ∧ fresh t = (r,u) ∧
    t.node r.self = none ∧ Lookup r u ∧ claim.item.eval = some x ∧ Invoked r u x v claim z

theorem wrapped_ok {claim h q z} (ok : wrapped claim h q = some z) : Wrapped claim h q z := by
  unfold wrapped at ok
  obtain ⟨⟨v,t⟩,arg,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,item,run⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,t,_,_,x,arg,rfl,(made t).1,static_get (of_decide_eq_true (guarded read)),item,invoked run⟩

def Inline (r : Receiver) (h : Memory) (q : Hook) (z : Memory) :=
  Lookup r (reset h) ∧
  ∃ x v u, q.expected.item.eval = some x ∧
    IteratorProposalGenerator.eval (reset h) q.argument = some (v,u) ∧
    q.converted = false ∧ Invoked r u x v q.expected z

theorem inline_ok {r h q z} (ok : inlineHook r h q = some z) : Inline r h q z := by
  unfold inlineHook at ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,item,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,arg,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,no,ok⟩ := Assign.bind_some_iff.mp ok
  exact ⟨static_get (of_decide_eq_true (guarded read)),x,v,u,item,arg,of_decide_eq_true (guarded no),
    invoked ok⟩

inductive Runs {α : Type} (rel : Memory → α → Memory → Prop) :
    Memory → List α → Memory → Prop where
  | nil : Runs rel h [] h
  | cons : rel h c t → Runs rel t cs z → Runs rel h (c::cs) z

theorem ran {α : Type} {rel : Memory → α → Memory → Prop}
    {f : Memory → α → Option Memory}
    (single : ∀ {h c t}, f h c = some t → rel h c t)
    {h cs z} (ok : run f h cs = some z) : Runs rel h cs z := by
  induction cs generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (single one) (ih rest)

def Verified : Program → Prop
  | .wrapper claim qs => ∃ t, Runs (Wrapped claim) initial qs t
  | .shared qs => ∃ r h t, fresh initial = (r,h) ∧ Runs (Inline r) h qs t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases out : execute p with
  | none => rw [out] at ok; cases ok
  | some t =>
    cases p with
    | wrapper => exact ⟨t,ran wrapped_ok out⟩
    | shared => exact ⟨_,_,t,rfl,ran inline_ok out⟩

end JsProof.Test262.IteratorProposalSkipped
