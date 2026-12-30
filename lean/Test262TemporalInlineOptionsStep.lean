import Test262TemporalInlineOptionsBindings

/-!
Link an assertion with the value computed for that exact argument list
and preserve the supplied options identity in the result heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

structure Checked (s : Subject) (h : Bool) (z : Row) (o : Outcome) : Prop where
  helpers : z.expected.helper = h
  computation : calculate s z.args = some o
  meaning : Calculation s z.args o
  verdict : Matched o z.expected

theorem accepted (ok : validRow s h z) : ∃ o, Checked s h z o := by
  rw [validRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases hit : calculate s z.args with
  | none => rw [hit] at ok; cases ok.2
  | some o =>
    rw [hit] at ok
    exact ⟨o,ok.1,hit,calculated hit,matched ok.2⟩

structure Step (strict h : Bool) (r : Realm) (func i : ObjectId) (s : Subject) (w : World S)
    (z : Row) (k : ObjectId) (actual : Objects.Value) (t : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.site.target
  receiver : Resolved r s i w
  run : ∃ u o, Prepared r func z.options w i k s z.args u ∧
    Checked s h z o ∧ ReturnedValue r s u o t ∧ actual = value u o ∧
    (∀ v, o = .fresh v → t.internal u.heap.nodes.length = some v)
  vacant : w.heap.node k = none
  keeps : t.heap.node k = some (object r func z.options)
  later : w.extendsHeap t

theorem step (strict : Bool) (ctx : Context r s i w) (parents : Parents r func w)
    (allowed : Allowed z.options) (ok : validRow s h z) :
    ∃ k actual t, Step strict h r func i s w z k actual t := by
  obtain ⟨o,valid⟩ := accepted ok
  obtain ⟨k,u,read⟩ := inputs ctx parents allowed valid.meaning
  obtain ⟨t,done,later⟩ := result r u valid.meaning
  refine ⟨k,value u o,t,ctx.global.resolved strict,resolved ctx,⟨u,o,read,valid,done,rfl,?_⟩,
    read.fresh,(later.2 _ _ read.retains).1,World.append read.later later⟩
  rintro v rfl
  exact resultSlot done

end JsProof.Test262.TemporalInlineOptions
