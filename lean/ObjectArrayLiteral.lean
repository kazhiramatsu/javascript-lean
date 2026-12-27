import ObjectArrayCreate

/-! Closed, nested ArrayLiteral evaluation. A slot omitted by an elision
has no descriptor. Each array reserves its fresh identity before any
nested array is evaluated. The initial empty instance cannot escape in
this grammar, so its own slot descriptors are committed together. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays

inductive Contents where
  | empty
  | hole (tail : Contents)
  | item (v : Value) (tail : Contents)
  | nested (items tail : Contents)
  deriving Repr, Lean.ToExpr

def Contents.length : Contents → Nat
  | .empty => 0
  | .hole tail | .item _ tail | .nested _ tail => tail.length + 1

variable {S : Type}

structure Factory (S : Type) where
  prototype : Option ObjectId
  brand : ObjectId → S → S

def Factory.blank (f : Factory S) := build f.prototype 0 []

def Factory.reserve (f : Factory S) (h : Heap S) : Heap S :=
  {(h.allocate f.blank).2 with extra := f.brand h.nodes.length h.extra}

def Factory.commit (f : Factory S) (h : Heap S) (id : ObjectId) (xs : Slots) :
    Option (Heap S) :=
  (literal f.prototype xs).map (h.setNode id)

private def cons (x : Option Value) (p : Slots × Heap S) : Slots × Heap S := (x :: p.1,p.2)

def Factory.accumulate (f : Factory S) (h : Heap S) : Contents → Option (Slots × Heap S)
  | .empty => some ([],h)
  | .hole tail => (f.accumulate h tail).map (cons none)
  | .item v tail => (f.accumulate h tail).map (cons (some v))
  | .nested child tail =>
    (f.accumulate (f.reserve h) child).bind fun (items,t) =>
      (f.commit t h.nodes.length items).bind fun next =>
        (f.accumulate next tail).map (cons (some (.object h.nodes.length)))

def Factory.create (f : Factory S) (h : Heap S) (es : Contents) :
    Option (ObjectId × Heap S) :=
  (f.accumulate (f.reserve h) es).bind fun (items,t) =>
    (f.commit t h.nodes.length items).map (Prod.mk h.nodes.length)

inductive Accumulates (f : Factory S) : Heap S → Contents → Slots → Heap S → Prop where
  | empty : Accumulates f start .empty [] start
  | hole : Accumulates f start tail xs t → Accumulates f start (.hole tail) (none :: xs) t
  | item : Accumulates f start tail xs t →
      Accumulates f start (.item v tail) (some v :: xs) t
  | nested : Accumulates f (f.reserve start) child inner u →
      literal f.prototype inner = some obj →
      Accumulates f (u.setNode start.nodes.length obj) tail xs t →
      Accumulates f start (.nested child tail) (some (.object start.nodes.length) :: xs) t

def Creates (f : Factory S) (h : Heap S) (es : Contents) (id : ObjectId) (t : Heap S) : Prop :=
  id = h.nodes.length ∧ ∃ xs u obj, Accumulates f (f.reserve h) es xs u ∧
    literal f.prototype xs = some obj ∧ t = u.setNode id obj

variable {f : Factory S} {h t : Heap S} {es : Contents} {id : ObjectId} {xs : Slots}

theorem Accumulates.run (done : Accumulates f h es xs t) :
    f.accumulate h es = some (xs,t) := by
  induction done with
  | empty => rfl
  | hole _ ih | item _ ih => rw [Factory.accumulate,ih]; rfl
  | nested _ made _ inner rest =>
    rw [Factory.accumulate,inner]
    dsimp only [Option.bind,Factory.commit]
    rw [made]
    dsimp only [Option.map]
    rw [rest]
    rfl

theorem accumulate_iff : f.accumulate h es = some (xs,t) ↔ Accumulates f h es xs t := by
  refine ⟨?_,Accumulates.run⟩
  intro ran
  induction es generalizing h xs t with
  | empty => cases ran; exact .empty
  | hole tail ih =>
    rw [Factory.accumulate] at ran
    obtain ⟨⟨_,_⟩,step,eq⟩ := Assign.map_some ran
    cases eq
    exact .hole (ih step)
  | item v tail ih =>
    rw [Factory.accumulate] at ran
    obtain ⟨⟨_,_⟩,step,eq⟩ := Assign.map_some ran
    cases eq
    exact .item (ih step)
  | nested child tail inner rest =>
    rw [Factory.accumulate] at ran
    obtain ⟨⟨_,_⟩,first,more⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨_,made,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨obj,ok,rfl⟩ := Assign.map_some made
    obtain ⟨⟨_,_⟩,step,eq⟩ := Assign.map_some last
    cases eq
    exact .nested (inner first) ok (rest step)

theorem create_iff : f.create h es = some (id,t) ↔ Creates f h es id t := by
  rw [Factory.create,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨xs,u⟩,done,after⟩
    obtain ⟨_,commit,eq⟩ := Assign.map_some after
    cases eq
    obtain ⟨obj,ok,rfl⟩ := Assign.map_some commit
    exact ⟨rfl,xs,u,obj,accumulate_iff.mp done,ok,rfl⟩
  · rintro ⟨rfl,xs,u,obj,done,ok,rfl⟩
    refine ⟨(xs,u),done.run,?_⟩
    simp only [Factory.commit,ok,Option.map_some]

theorem Creates.deterministic {j : ObjectId} {u : Heap S}
    (one : Creates f h es id t) (two : Creates f h es j u) : id = j ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((create_iff.mpr one).symm.trans (create_iff.mpr two)))

end JsProof.Objects.Arrays
