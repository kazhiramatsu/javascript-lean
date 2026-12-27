import Test262KeyedLikeBuild

/-!
Access the actual receiver and capture the callable methods once each.
A normally acquired record is required even for a size-only decision.
Values flowing to has are tested by strict equality.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

def getter (arg : Instance) : Calls ObjectBox.State := fun fn self args h =>
  if arg.getter = some fn ∧ self = .object arg.self ∧ args = [] then
    (.normal (.primitive (.number arg.shape.count)),h)
  else (.typeError,h)

def ops (arg : Instance) : Keyed.RecordOps ObjectBox.State :=
  {KeyedRecord.ops with
    read := fun h i k => Objects.get (getter arg) h i k (.object i) h.nodes.length
    callable := fun _ i => decide (i = arg.hasFn ∨ i = arg.keysFn)}

def lookup (arg : Instance) (s : KeyedTable.State) (i : ObjectId) :
    Option (Keyed.Table × Keyed.Record × World) := do
  let some ⟨.set,xs⟩ := s.table i | none
  let (.normal r,h) ← Keyed.prepare (ops arg) (KeyedTable.slots s) s.heap (.object i)
    (.object arg.self) | none
  guard (decide (r.has = arg.hasFn ∧ r.keys = arg.keysFn))
  return (xs,r,h)

def Captured (arg : Instance) (s : KeyedTable.State) (i : ObjectId) (xs : Keyed.Table)
    (r : Keyed.Record) (h : World) :=
  s.table i = some ⟨.set,xs⟩ ∧ Keyed.ReadRecord (ops arg) s.heap arg.self r h ∧
    r.has = arg.hasFn ∧ r.keys = arg.keysFn

def Branch.hits (v : V) (b : Branch) : Bool :=
  b.values.any fun d => ObjectBox.strict v (.primitive d)

def hasResult (v : V) : List Branch → Option Bool
  | [] => none
  | b::bs => if b.hits v then some b.result else hasResult v bs

inductive Returns (v : V) : List Branch → Bool → Prop
  | head : b.hits v = true → Returns v (b::bs) b.result
  | tail : b.hits v = false → Returns v bs result → Returns v (b::bs) result

variable {s : KeyedTable.State} {i : ObjectId} {arg : Instance} {xs : Keyed.Table}
  {r : Keyed.Record} {h : World} {v : V} {bs : List Branch} {b : Bool}

theorem getter_called {id : ObjectId} (yes : arg.getter = some id) :
    getter arg id (.object arg.self) [] h = (.normal (.primitive (.number arg.shape.count)),h) := by
  unfold getter;rw [ite_eq_left ⟨yes,rfl,rfl⟩]

theorem lookup_iff : lookup arg s i = some (xs,r,h) ↔ Captured arg s i xs r h := by
  constructor
  · intro ok
    unfold lookup at ok
    cases left : s.table i with
    | none => rw [left] at ok;cases ok
    | some t =>
      obtain ⟨kind,_⟩ := t
      rw [left] at ok
      cases kind <;> try contradiction
      have slot : KeyedTable.slots s i = some .set := by
        unfold KeyedTable.slots;rw [left];rfl
      dsimp only at ok
      rw [Keyed.receiver_ok slot] at ok
      obtain ⟨⟨res,_⟩,read,ok⟩ := unpack ok
      cases res <;> try contradiction
      obtain ⟨_,checked,done⟩ := unpack ok
      cases done;exact ⟨left,Keyed.record_iff.mp read,of_decide_eq_true (guarded checked)⟩
  · rintro ⟨left,read,checked⟩
    have slot : KeyedTable.slots s i = some .set := by
      unfold KeyedTable.slots;rw [left];rfl
    unfold lookup
    rw [left]
    dsimp only
    rw [Keyed.receiver_ok slot]
    refine repack (Keyed.record_iff.mpr read) ?_
    exact repack (x := ()) (by rw [decide_eq_true checked];rfl) rfl

theorem Captured.gets (ok : Captured arg s i xs r h) :
    ∃ raw t u w, Get (getter arg) s.heap arg.self Keyed.sizeKey (.object arg.self)
      s.heap.nodes.length (.normal raw,t) ∧
    Keyed.ReadSize (ops arg) s.heap arg.self r.size u ∧
    Get (getter arg) u arg.self Keyed.hasKey (.object arg.self)
      u.nodes.length (.normal (.object arg.hasFn),w) ∧
    Get (getter arg) w arg.self Keyed.keysKey (.object arg.self)
      w.nodes.length (.normal (.object arg.keysFn),h) := by
  obtain ⟨_,⟨_,u,w,size,has,keys⟩,one,two⟩ := ok
  have saved := size
  obtain ⟨_,_,_,_,first,_⟩ := size
  rw [one] at has
  rw [two] at keys
  exact ⟨_,_,u,w,get_iff.mpr first,saved,get_iff.mpr has.1,get_iff.mpr keys.1⟩

theorem has_iff : hasResult v bs = some b ↔ Returns v bs b := by
  constructor
  · intro ok
    induction bs with
    | nil => cases ok
    | cons a _ ih =>
      rw [hasResult] at ok
      cases hit : a.hits v with
      | true => rw [ite_eq_left hit] at ok;cases ok;exact .head hit
      | false => rw [hit] at ok;exact .tail hit (ih ok)
  · intro ok
    induction ok with
    | head hit => rw [hasResult,ite_eq_left hit]
    | tail miss _ ih => rw [hasResult,miss];exact ih
end JsProof.Test262.KeyedLike
