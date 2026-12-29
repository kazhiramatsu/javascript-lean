import Test262IteratorHTMLDDAFilterLoop

/-! Preserve all effects of the loop when stepping the second filter.
The second next call inspects its actual first result. The model does
not require the source to be exhausted or to contain only falsy items. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorHTMLDDAFilter
open Objects Iteration
open GeneratorMeta (V guarded)
open IteratorTrace (Memory data)
open IteratorForeign (Read)
open IteratorResult (doneKey valueKey)
open IteratorHTMLDDA (Atom eval evaluated Evaluates)
open IteratorConsumer (resume Resumed resumed)
open IteratorProxyBatch (Slot save restore)

def first (xs : List Atom) : Option Memory := do
  let (a,t) ← create initial xs
  let (b,u) ← spread t a
  let (p,h) ← begin u b
  guard (acquire p h)
  drain p a 11 h

def First (xs : List Atom) (z : Memory) := ∃ a t b u p h,
  Created initial xs a t ∧ Spread t a b u ∧ Begun u b p h ∧ Acquired p h ∧ Loop p a h z

theorem first_pass {xs z} (ok : first xs = some z) : First xs z := by
  unfold first at ok
  obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,copied,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,got,tail⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,_,_,_,created made,spread_ok copied,begun ran,acquired (guarded got),drained tail⟩

def inspect (h : Memory) (j : ObjectId) (k : Key) (a : Atom) : Option Memory := do
  let v ← Indexed.read h j k
  let (w,t) ← eval [] h a
  guard (Identity.same v w)
  return t

def Inspected (h : Memory) (j : ObjectId) (k : Key) (a : Atom) (t : Memory) :=
  ∃ v, Read h j k v ∧ Evaluates [] h a v t

theorem inspected {h j k a t} (ok : inspect h j k a = some t) : Inspected h j k a t := by
  unfold inspect at ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  cases (Identity.same_iff _ _).mp (guarded same)
  exact ⟨_,Indexed.get_data got,evaluated ran⟩

def second (q : Program) (h : Memory) : Option Memory := do
  let (a,t) ← create h q.second
  let (p,u) ← begin t a
  let (.normal (.object j),w) ← resume p.ops u p.helper .next [] | none
  let y ← inspect w j doneKey q.finished
  inspect y j valueKey q.answer

def Second (q : Program) (h z : Memory) := ∃ a t p u j w y,
  Created h q.second a t ∧ Begun t a p u ∧
  Resumed p.ops u p.helper .next (.normal (.object j),w) ∧
  Inspected w j doneKey q.finished y ∧ Inspected y j valueKey q.answer z

theorem second_pass {q h z} (ok : second q h = some z) : Second q h z := by
  unfold second at ok
  obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,start,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨_,done,more⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,_,_,_,_,created made,begun start,resumed ran,inspected done,inspected more⟩
  · cases rest

def check (p : Program) := ((first p.first).bind (second p)).isSome
def Verified (p : Program) := ∃ h z, First p.first h ∧ Second p h z

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : (first p.first).bind (second p) with
  | none => rw [ran] at ok; cases ok
  | some z =>
    obtain ⟨_,start,tail⟩ := Assign.bind_some_iff.mp ran
    exact ⟨_,z,first_pass start,second_pass tail⟩

structure Image where
  nodes : List Object
  frames : List Slot
  sequences : List (ObjectId × List Values.Datum)
  deriving Lean.ToExpr

def image (h : Memory) : Image :=
  ⟨h.nodes.drop initial.nodes.length,(data h).frames.map save,(data h).sequences⟩

def Image.expand (i : Image) : Memory :=
  let regs := {data initial with frames := i.frames.map restore, sequences := i.sequences}
  ⟨initial.nodes ++ i.nodes,{initial.extra with data := regs}⟩

def prepare (xs : List Atom) : Option (ObjectId × Handle × Memory) := do
  let (a,t) ← create initial xs
  let (b,u) ← spread t a
  let (p,h) ← begin u b
  guard (acquire p h)
  return (a,p,h)

structure Cut where
  src : ObjectId
  helper : Handle
  ready : Image
  out : Image
  deriving Lean.ToExpr

def propose (p : Program) : Option Cut := do
  let (a,b,h) ← prepare p.first
  let z ← drain b a 11 h
  return ⟨a,b,image h,image z⟩

theorem resumed_loop {xs : List Atom} {c : Cut}
    (start : prepare xs = some (c.src,c.helper,c.ready.expand))
    (loop : drain c.helper c.src 11 c.ready.expand = some c.out.expand) :
    first xs = some c.out.expand := by
  unfold prepare at start
  obtain ⟨⟨a,_⟩,made,rest⟩ := Assign.bind_some_iff.mp start
  obtain ⟨⟨b,_⟩,copied,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨p,_⟩,enter,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,got,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  unfold first
  exact Assign.bind_some_iff.mpr ⟨_,made,Assign.bind_some_iff.mpr ⟨_,copied,
    Assign.bind_some_iff.mpr ⟨_,enter,Assign.bind_some_iff.mpr ⟨_,got,loop⟩⟩⟩⟩

theorem replay {p : Program} {i : Image} (start : first p.first = some i.expand)
    (tail : (second p i.expand).isSome = true) : check p = true := by
  rw [check,start]
  exact tail

end JsProof.Test262.IteratorHTMLDDAFilter
