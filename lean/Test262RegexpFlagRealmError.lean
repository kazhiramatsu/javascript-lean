import Test262RegexpFlagRealmCapture

/-! BuiltinCallOrConstruct selects the realm of the active getter.
Even a prototype from the other realm has no OriginalFlags slot.
A TypeError is represented by a fresh object with a constructor
inherited from the active realm's TypeError prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagRealm
open Objects
open PrimitiveHome (key)

def owner (fn : ObjectId) : Option Side :=
  if fn = address .here .getter then some .here
  else if fn = address .there .getter then some .there else none

theorem home (r : Side) : owner (address r .getter) = some r := by cases r <;> rfl

def invoke (p : Pair) (fn : ObjectId) (v : Objects.Value) :
    Option (Objects.Completion Objects.Value) := do
  let r ← owner fn
  return RegExpFlags.has (address r .proto) (fun _ => none) (p.atSide r) v

theorem local_call (p : Pair) (r : Side) :
    invoke p (address r .getter) (.object (address r .proto)) = some (.normal .undef) := by
  rw [invoke,home]
  exact congrArg some (RegExpFlags.has_prototype (slot:=fun _ => none) rfl)

theorem mismatch (p : Pair) (cross : r ≠ s) :
    invoke p (address r .getter) (.object (address s .proto)) = some .typeError := by
  have different : address s .proto ≠ address r .proto :=
    fun eq => cross ((same_side (r:=r) (t:=s) .proto).mp eq.symm)
  rw [invoke,home]
  exact congrArg some (RegExpFlags.has_other (slot:=fun _ => none) rfl different)

def exception (r : Side) : Object := { prototype := some (address r .errorProto) }

def Constructor (h : Heap Unit) (i : ObjectId) (r : Side) :=
  ∀ call, Get call h i (key "constructor") (.object i) 2
    (.normal (.object (address r .typeError)),h)

theorem unique {h : Heap Unit} (a : Constructor h i r) (b : Constructor h i s) : r = s := by
  let call : Calls Unit := fun _ _ _ h => (.typeError,h)
  have eq := (a call).deterministic (b call)
  exact (same_side .typeError).mp (Objects.Value.object.inj
    (Objects.Completion.normal.inj (congrArg Prod.fst eq)))

structure Built (p : Pair) (h t : Heap Unit) (i : ObjectId) (r : Side) : Prop where
  native : IntrinsicOwn.Reads h (address r .typeError) (key "prototype")
    (.object (address r .errorProto))
  allocation : h.allocate (exception r) = (i,t)
  fresh : h.node i = none
  node : t.node i = some (exception r)
  constructor : Constructor t i r
  retained : Standard p t

theorem built (std : Standard p h) (r : Side) :
    Built p h (h.allocate (exception r)).2 (h.allocate (exception r)).1 r := by
  have saved : Standard p (h.allocate (exception r)).2 :=
    fun s k => Heap.allocate_preserves (std s k) _
  refine ⟨(lookup std r).2.2.2,rfl,h.allocate_fresh _,h.node_allocate _,?_,saved⟩
  intro call
  exact ⟨_,.parent (h.node_allocate (exception r)) rfl rfl
    (.own (saved r .errorProto)
      (show (contents p r .errorProto).own (key "constructor") =
        some (.data (.object (address r .typeError)) true false true) from rfl)),.data⟩

end JsProof.Test262.RegexpFlagRealm
