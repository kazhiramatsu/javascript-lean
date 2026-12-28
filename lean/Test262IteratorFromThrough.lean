import Test262IteratorFromMembers

/-!
Forward the original method's completion. Reading result.done or
result.value would mutate a concrete effects array. Returning the
object directly leaves that array unchanged. A separate call
subsequently returns an arbitrary primitive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

def arityObject (next leave : ObjectResult) : Env × V × Memory :=
  let h := setLocal (setLocal initial "nextArgs" true .undef) "returnArgs" true .undef
  let (a,h) := h.allocate func
  let (b,h) := h.allocate func
  let (i,t) := h.allocate {prototype := some root,properties :=
    [(nextKey,.fresh (.object a)),(returnKey,.fresh (.object b))]}
  (⟨[(a,.report "nextArgs" next),(b,.report "returnArgs" leave)],none⟩,.object i,t)

def arity (x y : Arity) : Option Memory := do
  let (env,v,h) := arityObject x.output y.output
  let (w,t) ← make env h v
  let (_,u) ← request env w t .next x.arguments
  guard (decide (localValue u "nextArgs" = some (.primitive (.number x.expected))))
  let (_,z) ← request env w u .leave y.arguments
  guard (decide (localValue z "returnArgs" = some (.primitive (.number y.expected))))
  return z

theorem arity_checks {x y z} (ok : arity x y = some z) :
    ∃ env v h w t a u b, arityObject x.output y.output = (env,v,h) ∧ make env h v = some (w,t) ∧
      request env w t .next x.arguments = some (a,u) ∧
      localValue u "nextArgs" = some (.primitive (.number x.expected)) ∧
      request env w u .leave y.arguments = some (b,z) ∧
      localValue z "returnArgs" = some (.primitive (.number y.expected)) := by
  obtain ⟨⟨w,t⟩,hit,rest⟩ := unpack ok
  obtain ⟨⟨a,u⟩,first,rest⟩ := unpack rest
  obtain ⟨_,one,rest⟩ := unpack rest
  obtain ⟨⟨b,j⟩,second,rest⟩ := unpack rest
  obtain ⟨_,two,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,w,t,a,u,b,rfl,hit,first,of_decide_eq_true (guarded one),second,
    of_decide_eq_true (guarded two)⟩

structure Access where
  callback : Env
  log : ObjectId
  result : ObjectId
  heap : Memory

def effect (q : Observed) : Access :=
  let (id,h) := initial.allocate IteratorStream.fresh
  let (a,h) := h.allocate func
  let (b,h) := h.allocate func
  let (i,t) := h.allocate {prototype := some root,properties :=
    [(doneKey,.accessor (some a) none true true),(valueKey,.accessor (some b) none true true)]}
  let env : Env := {users := [(a,.getter id q.doneLabel (.flag q.output.done)),
    (b,.getter id q.valueLabel q.output.value)]}
  ⟨env,id,i,t⟩

def throughOne (env : Env) (h : Memory) (v expected : V) : Option Memory := do
  let (added,subject,t) := target h (.answer v) []
  let env := {env with users := added.users ++ env.users}
  let (w,t) ← make env t subject
  let (actual,u) ← request env w t .next []
  guard (decide (actual = expected))
  return u

def through (q : Observed) : Option Memory := do
  let a := effect q
  let t ← throughOne a.callback a.heap (.object a.result) (.object a.result)
  guard (decide (IteratorStream.readArray t a.log = some (q.reads.map Value.primitive)))
  throughOne a.callback t (.primitive q.primitive) (.primitive q.expected)

theorem through_checks {q z} (ok : through q = some z) :
    let a := effect q
    ∃ t, throughOne a.callback a.heap (.object a.result) (.object a.result) = some t ∧
      IteratorStream.readArray t a.log = some (q.reads.map Value.primitive) ∧
      throughOne a.callback t (.primitive q.primitive) (.primitive q.expected) = some z := by
  obtain ⟨t,one,rest⟩ := unpack ok
  obtain ⟨_,yes,two⟩ := unpack rest
  exact ⟨t,one,of_decide_eq_true (guarded yes),two⟩

theorem exact_result {env : Env} {h f v i} (code : env.users.lookup f = some (.answer v))
    (available : callable env h f = true) :
    Iteration.From.apply (hooks env) root h (some ⟨i,.object f⟩) .next = some (.normal v,h) := by
  rw [Iteration.From.direct_next rfl (show (hooks env).callable h f = true from available)]
  change some (call env f (.object i) [] h) = _
  unfold call
  rw [code]
  rfl
end JsProof.Test262.IteratorFrom
