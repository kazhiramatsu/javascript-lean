import Test262StringForm

/-! Accessors used by String conversion. The code of a getter is
identified by an allocated function object. An inner function is
allocated when the getter returns it. Counter changes take effect
before the return or throw. An unknown accessor has no execution. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringGetter
open Objects
open Values (Datum Text)
open StringScripts (State World Body Member)

inductive Reply where
  | give (v : Datum)
  | function (body : Body)
  | raise
  deriving Repr, Lean.ToExpr

structure Getter where
  tick : Option String
  reply : Reply
  deriving Repr, Lean.ToExpr

abbrev Table := List (ObjectId × Getter)
abbrev Result := Outcome State Objects.Value

def finish (h : World) : Reply → Result
  | .give d => (.normal (.primitive d),h)
  | .function body =>
    let (j,t) := h.allocate {}
    (.normal (.object j),{t with extra.bodies := (j,body) :: t.extra.bodies})
  | .raise => StringScripts.raiseError h

def read (table : Table) (j : ObjectId) (h : World) : Option Result := do
  let (_,body) ← table.find? (fun p => p.1 == j)
  let t ← StringScripts.bump body.tick h
  return finish t body.reply

def call (table : Table) : Calls State :=
  fun j _ _ h => (read table j h).getD (.typeError,h)

def lookup (table : Table) (h : World) (i : ObjectId) (k : Key) : Option Result := do
  let site ← search h i k 3
  match site.map Found.descriptor with
  | some (.accessor (some j) ..) => read table j h
  | d => return readDescriptor (call table) h (.object i) d

def operations (table : Table) : Strings.Ops State :=
  {StringScripts.operations with
    conversion := ⟨lookup table,StringScripts.callable,StringScripts.call⟩}

variable {table : Table} {h t : World} {i j owner : ObjectId} {k : Key}
    {out : Result} {setter : Option ObjectId} {e c : Bool}

theorem lookup_getter (site : search h i k 3 =
    some (some ⟨owner,.accessor (some j) setter e c⟩)) :
    lookup table h i k = read table j h := by
  rw [lookup,site];rfl

theorem lookup_sound (ok : lookup table h i k = some out) :
    Get (call table) h i k (.object i) 3 out := by
  apply get_iff.mpr
  obtain ⟨site,found,result⟩ := Assign.bind_some_iff.mp ok
  rw [Objects.get,found,Option.map_some]
  cases hit : site.map Found.descriptor with
  | none => rw [hit] at result;exact result
  | some desc =>
    rw [hit] at result
    cases desc with
    | data => exact result
    | accessor fn setter =>
      cases fn with
      | none => exact result
      | some j =>
        change read table j h = some out at result
        change some ((read table j h).getD _) = some out
        rw [result];rfl

theorem with_receiver (site : search h i k 3 =
    some (some ⟨owner,.accessor (some j) setter e c⟩)) (ok : lookup table h i k = some out) :
    read table j h = some out ∧ call table j (.object i) [] h = out := by
  rw [lookup_getter site] at ok
  exact ⟨ok,by rw [call,ok];rfl⟩

theorem getter_step (ok : read table j h = some out) :
    ∃ id b u, table.find? (fun p => p.1 == j) = some (id,b) ∧
      StringScripts.bump b.tick h = some u ∧ finish u b.reply = out := by
  obtain ⟨⟨id,b⟩,entry,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,bumped,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨id,b,u,entry,bumped,Option.some.inj last⟩

theorem tick_survives {name : String} {body : Reply}
    (hit : table.find? (fun p => p.1 == j) = some (j,⟨some name,body⟩))
    (ok : read table j h = some out) :
    out.2.extra.ticks = name :: h.extra.ticks := by
  obtain ⟨id,b,u,entry,change,rfl⟩ := getter_step ok
  rw [hit] at entry
  cases entry
  have ticks := (StringScripts.incremented change).1
  cases body <;> exact ticks

theorem fresh_method (body : Body) (h : World) :
    ∃ u, finish h (.function body) = (.normal (.object h.nodes.length),u) ∧
      StringScripts.user u h.nodes.length = some body ∧
      u.nodes.length = h.nodes.length + 1 ∧ u.extra.ticks = h.extra.ticks := by
  refine ⟨_,rfl,?_,?_,rfl⟩
  · change ((List.find? (fun p : ObjectId × Body => p.1 == h.nodes.length)
      ((h.nodes.length,body) :: h.extra.bodies)).map Prod.snd) = _
    rw [List.find?_cons]
    rw [show ((h.nodes.length,body).1 == h.nodes.length) = true from decide_eq_true rfl]
    rfl
  · change (h.nodes ++ [({} : Object)]).length = _
    rw [List.length_append];rfl

end JsProof.Test262.StringGetter
