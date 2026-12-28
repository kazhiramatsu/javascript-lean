import Test262IteratorReentryRead

/-!
Project a getter execution with a private cursor into an ordinary
Get. Keep search, call identity, receiver and empty argument list.
The unsupported callback branch is never evidence for an exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)

structure Context where
  owner : ObjectId
  iterator : ObjectId
  fn : ObjectId
  length : Number

def write (w : Level) (x : String) (v : V) : Level :=
  {w with heap.extra.locals := ⟨x,v,false⟩ :: w.heap.extra.locals}

theorem local_read (w : Level) (x : String) (v : V) :
    (write w x v).heap.extra.read x = some v := by
  rw [StringScripts.State.read,StringScripts.State.binding]
  dsimp only [write]
  rw [List.find?_cons]
  have eq : (x == x) = true := decide_eq_true rfl
  dsimp only
  rw [eq]
  rfl

def source (p : Program) (fn : ObjectId) :=
  let slots := match p.data with
    | none => []
    | some (a,b) => Arrays.cells 0 [some (.primitive a),some (.primitive b)]
  proto 0 (slots ++ [(Assign.lengthKey,.accessor (some fn) none true true)])

def prepare (p : Program) : Option (Context × Level) := do
  let (a,h) := initial.allocate {}
  let (fn,t) := h.allocate (proto base.kind.functionPrototype)
  let s ← invoke (t.setNode a (source p fn)) true a p.method
  let u := write (write s.active "iterator" (.object s.id)) "nestedKey" .undef
  return (⟨a,s.id,fn,p.size⟩,write u "nested" (flag false))

theorem prepared {p c w} (ok : prepare p = some (c,w)) :
    w.cursor.source = some c.owner ∧ w.cursor.index = 0 ∧ w.cursor.kind = p.method.kind ∧
      w.heap.extra.read "nested" = some (flag false) ∧ c.length = p.size := by
  obtain ⟨s,made,eq⟩ := unpack ok
  cases eq
  obtain ⟨_,_,rfl,_⟩ := IteratorIndexed.invoked made
  exact ⟨rfl,rfl,rfl,local_read _ _ _,rfl⟩

abbrev Answer := Objects.Completion V × Level
abbrev Body := Level → Option Answer

def getterAt (c : Context) (w : Level) (i : ObjectId) : Bool :=
  match search w.heap i Assign.lengthKey w.heap.nodes.length with
  | some (some ⟨owner,.accessor (some fn) none true true⟩) =>
    decide (i = c.owner ∧ owner = i ∧ fn = c.fn)
  | _ => false

def access (c : Context) (body : Body) (w : Level) (i : ObjectId) : Option Answer := do
  guard (getterAt c w i)
  body w

def calls (c : Context) (body : Body) (slot : Cursor) : Calls StringScripts.State :=
  fun fn self args h =>
    if (fn == c.fn) && decide (self = .object c.owner) && args.isEmpty then
      match body ⟨h,slot⟩ with
      | some (exit,z) => (exit,z.heap)
      | none => (.typeError,h)
    else (.typeError,h)

theorem accessed {c body w i exit z} (ok : access c body w i = some (exit,z)) :
    i = c.owner ∧ body w = some (exit,z) ∧
    Get (calls c body w.cursor) w.heap i Assign.lengthKey (.object i)
      w.heap.nodes.length (exit,z.heap) := by
  obtain ⟨_,yes,ran⟩ := unpack ok
  have seen := guarded yes
  unfold getterAt at seen
  split at seen
  next owner fn path =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true seen
    refine ⟨rfl,ran,_,search_iff.mpr path,?_⟩
    have called : calls c body w.cursor c.fn (.object c.owner) [] w.heap = (exit,z.heap) := by
      unfold calls
      have same : (c.fn == c.fn) = true := Nat.beq_refl _
      rw [same,decide_eq_true rfl]
      change (match body w with
        | some (e,t) => (e,t.heap)
        | none => (.typeError,w.heap)) = _
      rw [ran]
    rw [← called]
    exact .getter
  · cases seen

def measure (c : Context) (body : Body) (w : Level) (i : ObjectId) : Option (Nat × Level) := do
  let (.normal (.primitive (.number n)),t) ← access c body w i | none
  return (ArraySearch.toLength (ArraySearch.truncate n),t)

theorem measured {c body w i len t} (ok : measure c body w i = some (len,t)) :
    ∃ n, access c body w i = some (.normal (.primitive (.number n)),t) ∧
      len = ArraySearch.toLength (ArraySearch.truncate n) ∧ len ≤ ArraySearch.limit := by
  obtain ⟨⟨exit,_⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | number n => cases rest;exact ⟨n,ran,rfl,ArraySearch.length_bounded _⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def engine (c : Context) (body : Body) : Engine :=
  {IteratorIndexed.ordinary with length := measure c body}

def guardedBody (c : Context) : Body := fun w => do
  guard (decide (w.heap.extra.read "nested" = some (flag true)))
  return (.normal (.primitive (.number c.length)),w)

def active (c : Context) (w : Level) : State := ⟨c.owner,c.iterator,w,none⟩
def mark (w : Level) := write w "nested" (flag true)
end JsProof.Test262.IteratorReentry
