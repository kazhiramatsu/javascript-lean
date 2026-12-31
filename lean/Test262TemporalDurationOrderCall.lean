import Test262TemporalDurationOrderProgram

/-!
Read the static method, copy each initialized Duration in argument order, and only then read relativeTo on a fresh null-prototype object. Both copies and the options allocation precede the field equality shortcut.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held Created)
open DurationOrder (resolve Computes)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {x : String}

open TemporalPrecision (Bag Seen)
variable {c : Call} {env : Names ObjectId} {table : Names Duration}

def args (i j : ObjectId) (explicit : Bool) : List V :=
  [.object i,.object j] ++ if explicit then [.undef] else []

def bag (explicit : Bool) : Bag := if explicit then .missing else .absent

def argument : Nat → List V → V
  | _,[] => .undef
  | 0,x::_ => x
  | n+1,_::rest => argument n rest

structure Arguments (i j : ObjectId) (explicit : Bool) (xs : List V) : Prop where
  left : argument 0 xs = .object i
  right : argument 1 xs = .object j
  option : argument 2 xs = .undef
  list : xs = .object i :: (bag explicit).arguments j 0

theorem supplied (i j : ObjectId) (explicit : Bool) :
    Arguments i j explicit (args i j explicit) := by
  cases explicit <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Copy (r : Realm) (w : World S) (i : ObjectId) (a : Duration) (t : World S) : Prop where
  source : Held r w (point a) i
  fresh : ∃ k, Created r w (point a) k t ∧ Held r t (point a) k ∧ k ≠ i

theorem copy (held : Held r w (point a) i) (ok : a.valid = true) :
    ∃ t, Copy r w i a t ∧ w.extendsHeap t := by
  obtain ⟨k,t,made,present,ext⟩ := TemporalRound.create (p := point a) r w ok
  refine ⟨t,⟨held,k,made,present,?_⟩,ext⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := held.ready
  rw [← eq,made.2.2.1] at node
  cases node

structure Defaults (w : World S) (explicit : Bool) (t : World S) : Prop where
  object : ∃ k, w.heap.node k = none ∧ k = w.heap.nodes.length ∧ t = w.push {} none ∧
    t.heap.node k = some {} ∧ t.internal k = none ∧
    Seen t k (bag explicit) .relativeTo ∧ (bag explicit).lookup .relativeTo = .undef

theorem defaults (w : World S) (explicit : Bool) :
    ∃ t, Defaults w explicit t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,blank,ext⟩ := World.push_state w {} none
  refine ⟨_,⟨_,fresh,rfl,rfl,node,blank,?_,?_⟩,ext⟩
  · intro calls
    cases explicit <;> exact ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
  · cases explicit <;> rfl

inductive Observe (r : Realm) (e : TypeErrorInfo) (v : World S) :
    Expect → DurationOrder.Result → World S → Prop where
  | thrown {z : World S} : TemporalTypes.Caught r e v z .range → Observe r e v .range .missing z
  | returned {same : Bool} {n k : Int} : (Number.ofInt k).sameValue (.ofInt n) = same →
      Observe r e v (.test same n) (.number k) v

theorem observe {goal y} (home : Scope r e fn realmKey v) (hit : matchesResult goal y = true) :
    ∃ z, Observe r e v goal y z ∧ v.extendsHeap z := by
  cases goal <;> cases y
  · obtain ⟨z,caught,ext⟩ := TemporalTypes.caught home.initial.errors .range
    exact ⟨_,.thrown caught,ext⟩
  · cases hit
  · cases hit
  · exact ⟨_,.returned (of_decide_eq_true hit),World.unchanged _⟩

structure Performed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (env : Names ObjectId)
    (c : Call) (w z : World S) : Prop where
  listed : Method.compare.site.target.Listed
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn Method.compare.site.target
  callable : r.calls r.fn = true
  run : ∃ i j a b t u v y, find c.left env = some i ∧ find c.right env = some j ∧
    Arguments i j c.supplied (args i j c.supplied) ∧ Copy r w i a t ∧ Copy r t j b u ∧
    Defaults u c.supplied v ∧ Computes a b y ∧ Observe r e v c.goal y z

theorem perform (strict : Bool) (home : Scope r e fn realmKey w)
    (agree : Agrees r w table env) (ok : accepts table c = true) :
    ∃ z, Performed strict r e env c w z ∧ w.extendsHeap z := by
  unfold accepts at ok
  cases ha : find c.left table with
  | none => rw [ha] at ok; cases ok
  | some a =>
    rw [ha] at ok
    change (find c.right table).any (fun b => matchesResult c.goal (resolve a b)) = true at ok
    cases hb : find c.right table with
    | none => rw [hb] at ok; cases ok
    | some b =>
      rw [hb] at ok
      obtain ⟨i,left,h,va⟩ := agree.hit _ _ ha
      obtain ⟨j,right,g,vb⟩ := agree.hit _ _ hb
      obtain ⟨t,first,wt⟩ := copy h va
      obtain ⟨u,second,tu⟩ := copy (g.more wt) vb
      obtain ⟨v,read,uv⟩ := defaults u c.supplied
      have wv := World.append (World.append wt tu) uv
      obtain ⟨z,seen,vz⟩ := observe (goal := c.goal) (y := resolve a b) (home.keep wv) ok
      have live := home.initial.home.live
      have admitted : Method.compare.site.target.admitted = true := by decide
      exact ⟨_,⟨TemporalBuiltin.listed admitted,live.resolved strict,live.callable,
        i,j,a,b,t,u,v,_,left,right,supplied ..,first,second,read,
        DurationOrder.computes va vb,seen⟩,World.append wv vz⟩

end JsProof.Test262.TemporalDurationOrder
