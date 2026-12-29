import Test262YieldLiteralFlow

/-!
The client reads both fields before a new next call. The getter-free
result objects cannot mutate the realm. A test call may allocate a
match array and update the heap. Its successor carries exactly that
heap while retaining the pending generator continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open StringScripts (World)
open JsProof.Test262.RegExpContext (invoke project Invoked invoked)

def examine (form : Form) (m : Memory) (v : V) : Option (V × Memory) :=
  match form,v with
  | .template ..,_ => some (v,m)
  | .regexp rx subject,.object i => test m i rx subject
  | _,_ => none

inductive Examined : Form → Memory → V → V → Memory → Prop where
  | template : Examined (.template t n) m v v m
  | test {rx : Test262.RegExpContext.Literal} {subject i a} {m t : Memory} :
      m.pattern = some i → StringFlags.original m.realm.scope i = some rx.flags →
      Invoked rx.rule i .test (.text subject) m.realm.heap (.normal a,t.realm.heap) →
      t.assigned = m.assigned → t.complete = m.complete → t.sent = m.sent →
      Examined (.regexp rx subject) m (.object i) (flag a.isSome) t

theorem examined {form m v y t} (ok : examine form m v = some (y,t)) :
    Examined form m v y t := by
  cases form with
  | template => cases ok; exact .template
  | regexp =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨same,flags,_,called,rfl,x,b,sent⟩ := tested ok
      exact .test same flags called x b sent

def fields (m : Memory) (i : ObjectId) : Option (V × V) := do
  let b ← read m i (key "done")
  let v ← read m i (key "value")
  return (b,v)

def Fields (m : Memory) (i : ObjectId) (done value : V) :=
  Get StringScripts.getter m.realm.heap i (key "done") (.object i) 3 (.normal done,m.realm.heap) ∧
  Get StringScripts.getter m.realm.heap i (key "value") (.object i) 3 (.normal value,m.realm.heap)

theorem viewed {m i b v} (ok : fields m i = some (b,v)) : Fields m i b v := by
  obtain ⟨_,hit,more⟩ := unpack ok
  obtain ⟨_,found,last⟩ := unpack more
  cases last
  exact ⟨got hit,got found⟩

def marks (s t u : Memory) (first seen last result : V) :=
  [flag s.complete,s.assigned,flag t.complete,t.assigned,first,seen,
    u.assigned,flag u.complete,last,result]

def execute (p : Plan) : Option (List V) := do
  let (i,t) ← next (initial p) .undef
  let (b,v) ← fields t.store i
  let (seen,m) ← examine p.form t.store v
  let (j,u) ← next ⟨t.phase,m⟩ (p.form.input m)
  let (d,w) ← fields u.store j
  return marks (start p) t.store u.store b seen d w

def Ran (p : Plan) (vs : List V) :=
  ∃ i t b v seen m j u d w,
    Stepped (initial p) .undef i t ∧ Fields t.store i b v ∧ Examined p.form t.store v seen m ∧
    Stepped ⟨t.phase,m⟩ (p.form.input m) j u ∧ Fields u.store j d w ∧
    vs = marks (start p) t.store u.store b seen d w

theorem ran {p vs} (ok : execute p = some vs) : Ran p vs := by
  obtain ⟨⟨i,t⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨b,v⟩,early,ok⟩ := unpack ok
  obtain ⟨⟨y,m⟩,test,ok⟩ := unpack ok
  obtain ⟨⟨j,u⟩,second,ok⟩ := unpack ok
  obtain ⟨⟨d,w⟩,late,ok⟩ := unpack ok
  cases ok
  exact ⟨i,t,b,v,y,m,j,u,d,w,stepped first,viewed early,examined test,
      stepped second,viewed late,rfl⟩

def answers (p : Program) := p.expected.map (Expected.value (start p.plan).sent)
def verify (p : Program) := decide (execute p.plan = some (answers p))
theorem verified {p : Program} (ok : verify p = true) : Ran p.plan (answers p) :=
  ran (of_decide_eq_true ok)

end JsProof.Test262.YieldLiteral
