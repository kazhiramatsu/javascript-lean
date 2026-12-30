import Test262TemporalLunarUpdateValue

/-!
A call evaluates an ordinary argument object after method lookup. Its
properties are read back, merged, and resolved with the receiver's calendar.
A fresh result becomes the next receiver. Neither the initial instance
nor the receiver may lose its identity or change its slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalDistance (Live)

variable {S : Type} {w t u : World S} {r : Host} {p : Params} {a b : DateValue}
  {i j : ObjectId} {store : Calendars}
  {x : Action} {initial : DateValue} {k : ObjectId}

def advance (p : Params) (a : DateValue) (x : Action) : Option DateValue := do
  let .normal b ← Civil.change a p.system p.kind x.extra | none
  return b

def permits (p : Params) (initial b : DateValue) (x : Action) :=
  TagOrder.ordinary (dateFields x.extra) && (payload p.kind b).valid &&
    agrees p b (x.expected p (read p initial))

theorem resolved (h : advance p a x = some b) :
    Changed a p.system p.kind x.extra (.normal b) ∧
    Resolved ((a.fields p.kind).merge p.system.eras (x.extra.prepare p.system.eras p.kind))
      p.system p.kind b := by
  unfold advance at h
  cases hc : Civil.change a p.system p.kind x.extra with
  | none => rw [hc] at h; cases h
  | some z =>
    rw [hc] at h
    cases z with
    | typeError => cases h
    | normal b =>
      cases h
      have applied := Civil.changed hc
      exact ⟨applied,by cases applied with | returned _ _ built => exact built⟩

def argument (r : Host) (w : World S) (x : Action) :=
  w.push (bag r (dateFields x.extra)) none

structure Updated (r : Host) (p : Params) (initial : DateValue) (k : ObjectId)
    (w : World S) (store : Calendars) (a : DateValue) (i : ObjectId) (x : Action)
    (t : World S) (b : DateValue) (j : ObjectId) : Prop where
  original : Held r p initial w store k
  receiver : Held r p a w store i
  lookup : Lookup r w i
  callable : r.calls r.fn
  call : Accepts p (argument r w x) i w.heap.nodes.length
  reads : allRead (argument r w x).heap w.heap.nodes.length (dateFields x.extra)
  result : Changed a p.system p.kind x.extra (.normal b)
  created : ∃ u, Built r (argument r w x) p.kind b j u ∧ Projection r p b u t
  fresh : i ≠ j ∧ k ≠ j
  slot : Held r p b t (put store j p.system) j
  saved : Held r p initial t (put store j p.system) k
  previous : Held r p a t (put store j p.system) i
  binding : Bound x j
  helper : Observed p b (x.expected p (read p initial))
  kept : w.extendsHeap t

theorem update (live : Live r p w) (orig : Held r p initial w store k)
    (here : Held r p a w store i) (change : advance p a x = some b)
    (ok : permits p initial b x) :
    ∃ t j, Updated r p initial k w store a i x t b j := by
  rw [permits,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨answer,stored⟩ := resolved change
  have passed := observed stored ok.2
  obtain ⟨_,node,_,ex⟩ := w.push_state (bag r (dateFields x.extra)) none
  obtain ⟨j,u,made,eu⟩ := build r (argument r w x) ok.1.2
  obtain ⟨t,projection,et⟩ := project r u passed
  have old := (here.keep ex).fresh made.1.2.1
  have first := (orig.keep ex).fresh made.1.2.1
  have more := World.append ex (World.append eu et)
  exact ⟨t,j,orig,here,here.lookup live,live.before.fields.live.global.site.callable,
    (here.keep ex).accepts _,readAll node ok.1.1,answer,⟨u,made,projection⟩,
    ⟨old,first⟩,(assigned p store made).keep et,(orig.keep more).other first,
    (here.keep more).other old,bound x j,passed,more⟩

def all (p : Params) (initial a : DateValue) : List Action → Bool
  | [] => true
  | x::xs =>
    match advance p a x with
    | none => false
    | some b => permits p initial b x && all p initial b xs

inductive Steps (r : Host) (p : Params) (initial : DateValue) (k : ObjectId) :
    World S → Calendars → DateValue → ObjectId → List Action → World S → Prop where
  | done {w : World S} {store : Calendars} {a : DateValue} {i : ObjectId} : Steps r p initial k w store a i [] w
  | next {w u t : World S} {store : Calendars} {a b : DateValue} {i j : ObjectId}
      {x : Action} {xs : List Action} : Updated r p initial k w store a i x u b j →
    Steps r p initial k u (put store j p.system) b j xs t →
    Steps r p initial k w store a i (x::xs) t

theorem run {xs : List Action} (live : Live r p w)
    (orig : Held r p initial w store k) (here : Held r p a w store i)
    (ok : all p initial a xs) : ∃ t, Steps r p initial k w store a i xs t ∧ w.extendsHeap t := by
  induction xs generalizing w a i store with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    rw [all] at ok
    cases eq : advance p a x with
    | none => rw [eq] at ok; cases ok
    | some b =>
      rw [eq] at ok
      obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u,j,step⟩ := update live orig here eq h
      obtain ⟨t,steps,ex⟩ := ih (live.keep step.kept) step.saved step.slot tail
      exact ⟨t,.next step steps,World.append step.kept ex⟩

end JsProof.Test262.TemporalLunarUpdate
