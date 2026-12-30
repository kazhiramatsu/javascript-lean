import Test262TemporalIntlCalendarBinder

/-!
Object literals for from and relativeTo. The calendar and relativeTo
reads are ordinary data accesses in the resulting heap. This holds after
copying both Duration inputs to compare, before looking up any date fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

def bag (r : Realm) (entries : Bag) (i : ObjectId) :=
  (TemporalTypes.build r entries).put (key "calendar") (.data (.object i) true true true)

def options (r : Realm) (op : Method) (j : ObjectId) :=
  let o : Object := {prototype := some r.objectProto}
  let settings := match op.unit with
    | none => o
    | some k => o.put (key k) (.data (.primitive (.text (ascii "months"))) true true true)
  settings.put (key "relativeTo") (.data (.object j) true true true)

def InBag (w : World S) (j i : ObjectId) :=
  w.internal j = none ∧ Reads w.heap j (key "calendar") (.object i)

def Earlier (op : Method) (w : World S) (arg : ObjectId) :=
  op = .round → ∀ call, Get call w.heap arg (key "largestUnit") (.object arg) 2
    (.normal .undef,w.heap)

theorem beforeRelative {r : Realm} {w : World S} {op : Method} {j i : ObjectId}
    (clean : Clean r w) (node : w.heap.node i = some (options r op j)) :
    Earlier op w i := by
  intro eq call
  cases eq
  obtain ⟨base,root,missing,last⟩ := clean.absent
  exact ⟨_,Search.parent node rfl rfl (.missing root missing last),Objects.Read.absent⟩

inductive Path (op : Method) (w : World S) (i arg : ObjectId) : Prop where
  | direct : op = .replace → arg = i → Path op w i arg
  | field : op = .fromBag → InBag w arg i → Path op w i arg
  | relative {j} : op.relative = true → w.internal arg = none → Earlier op w arg →
      Reads w.heap arg (key "relativeTo") (.object j) → InBag w j i → Path op w i arg

def Formed (strict : Bool) (r : Realm) (p : Program) (i arg : ObjectId)
    (w u t : World S) : Prop :=
  if p.site.method = .replace then
    w = u ∧ u = t ∧ arg = i
  else
    let j := w.heap.nodes.length
    u = w.push (bag r p.fields i) none ∧
      if p.site.method.relative then
        Bound strict "relativeTo" (.object j) ∧ arg = u.heap.nodes.length ∧
          t = u.push (options r p.site.method j) none
      else
        Bound strict "bag" (.object j) ∧ arg = j ∧ t = u

/-- The intermediate world has the local binding. The method is retrieved
there, before evaluating the options literal in the call expression. -/
structure Argument (strict : Bool) (r : Realm) (p : Program) (i arg : ObjectId)
    (w u t : World S) : Prop where
  evaluation : Formed strict r p i arg w u t
  binding : w.extendsHeap u
  actual : u.extendsHeap t
  lookup : ∀ z, t.extendsHeap z → Path p.site.method z i arg

variable {S : Type}

theorem argument (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (w : World S) (clean : Clean r w) :
    ∃ arg u t, Argument strict r p i arg w u t := by
  by_cases direct : p.site.method = .replace
  · refine ⟨i,w,w,?_,World.unchanged _,World.unchanged _,fun _ _ => .direct direct rfl⟩
    rw [Formed,ite_eq_left direct]
    exact ⟨rfl,rfl,rfl⟩
  let j := w.heap.nodes.length
  let u := w.push (bag r p.fields i) none
  obtain ⟨_,node,empty,wu⟩ := World.push_state w (bag r p.fields i) none
  have field : ∀ z, u.extendsHeap z → InBag z j i := by
    intro z uz
    obtain ⟨base,same⟩ := uz.2 _ _ node
    exact ⟨same.trans empty,IntrinsicOwn.reads base (Object.own_put _ _ _)⟩
  cases rel : p.site.method.relative with
  | true =>
    let opts := options r p.site.method j
    obtain ⟨_,created,plain,ut⟩ := World.push_state u opts none
    refine ⟨u.heap.nodes.length,u,u.push opts none,?_,wu,ut,?_⟩
    · rw [Formed,ite_eq_right direct,rel]
      exact ⟨rfl,bound _ _ _,rfl,rfl⟩
    intro z tz
    obtain ⟨base,same⟩ := tz.2 _ _ created
    have cleanZ := ((clean.later wu).later ut).later tz
    exact .relative rel (same.trans plain) (beforeRelative cleanZ base)
      (IntrinsicOwn.reads base (Object.own_put _ _ _))
      (field z (World.append ut tz))
  | false =>
    have fromBag : p.site.method = .fromBag := by
      cases m : p.site.method <;> rw [m] at rel <;> try cases rel
      exact (direct m).elim
    refine ⟨j,u,u,?_,wu,World.unchanged _,fun z e => .field fromBag (field z e)⟩
    rw [Formed,ite_eq_right direct,rel]
    exact ⟨rfl,bound _ _ _,rfl,rfl⟩

end JsProof.Test262.TemporalIntlCalendar
