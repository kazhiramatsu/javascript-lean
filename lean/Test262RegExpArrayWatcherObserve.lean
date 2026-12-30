import Test262RegExpArrayWatcherInvoke

/-! Check the result, then materialize the complete accessor descriptor.
The final empty array has no own index and reads through the prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

def answers (p : Program) (i : ObjectId) : List Lookup :=
  binding p.setup.names.answer (.object i) ::
  ⟨i,Assign.lengthKey,number p.size⟩ ::
  p.rows.map fun row => ⟨i,Assign.indexKey row.index,text row.letter⟩

def owns (o : Object) (row : Row) :=
  o.own (Assign.indexKey row.index) = some (.fresh (text row.letter))

def ownRows (o : Object) (xs : List Row) :=
  xs.all fun row => decide (o.own (Assign.indexKey row.index) = some (.fresh (text row.letter)))

theorem own_rows (ok : ownRows o xs = true) : ∀ r ∈ xs, owns o r := by
  induction xs with
  | nil => intro r hit;cases hit
  | cons a rest ih =>
    rw [ownRows,List.all_cons] at ok
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro r hit
    cases hit with
    | head => unfold owns;exact of_decide_eq_true here
    | tail _ seen => exact ih tail r seen

def inspect (p : Program) (i : ObjectId) (h : World) : Bool :=
  match h.node i with
  | some o => resolve h (answers p i) && ownRows o p.rows
  | none => false

def Inspected (p : Program) (i : ObjectId) (h : World) :=
  Resolved h (answers p i) ∧ ∃ o, h.node i = some o ∧ ∀ row ∈ p.rows, owns o row

theorem inspected (ok : inspect p i h = true) : Inspected p i h := by
  unfold inspect at ok
  split at ok
  next o seen =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨resolved a,o,seen,own_rows b⟩
  next => cases ok

def mirror (p : Setup) (h : World) : Option (ObjectId × World) := do
  guard (resolve h descriptorPath)
  let o ← h.node 1
  let d ← o.own (Assign.indexKey p.index)
  let (i,t) := h.allocate (DescriptorScripts.attributes d)
  return (i,← place t p.names.desc (.object i))

def Mirrored (p : Setup) (h : World) (i : ObjectId) (u : World) :=
  Resolved h descriptorPath ∧ ∃ o d t, h.node 1 = some o ∧
    o.own (Assign.indexKey p.index) = some d ∧
    h.allocate (DescriptorScripts.attributes d) = (i,t) ∧
    h.node i = none ∧ t.node i = some (DescriptorScripts.attributes d) ∧
    (∀ f : Objects.Properties.Field, (DescriptorScripts.attributes d).own f.key =
      (DescriptorMirror.projection d f).map Descriptor.fresh) ∧
    Placed t p.names.desc (.object i) u

theorem mirrored (ok : mirror p h = some (i,u)) : Mirrored p h i u := by
  obtain ⟨_,path,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,b⟩ := Assign.bind_some_iff.mp a
  obtain ⟨d,own,c⟩ := Assign.bind_some_iff.mp b
  obtain ⟨t,write,done⟩ := Assign.bind_some_iff.mp c
  cases done
  exact ⟨resolved (GeneratorMeta.guarded path),o,d,_,node,own,rfl,
    h.allocate_fresh (DescriptorScripts.attributes d),h.node_allocate _,DescriptorMirror.field _,placed write⟩

def fields (p : Program) (i : ObjectId) : List Lookup :=
  [binding p.setup.names.desc (.object i),⟨i,key "get",.object getterId⟩,
   binding p.setup.names.getter (.object getterId),⟨i,key "set",.object setterId⟩,
   binding p.setup.names.setter (.object setterId),⟨i,key "enumerable",flagValue p.enumerable⟩,
   ⟨i,key "configurable",flagValue p.configurable⟩]

def empty := Arrays.build (some 1) 0 []

def inheritValue (p : Program) (h : World) : Option World := do
  let (i,t) := h.allocate empty
  let (.normal v,u) ← Objects.get (handlers p.setup) t i (Assign.indexKey p.setup.index) (.object i) 3
    | none
  guard (decide (v = text p.inherited))
  return u

def Inherited (p : Program) (h u : World) :=
  ∃ i t, Arrays.literal (some 1) [] = some empty ∧ h.allocate empty = (i,t) ∧
    h.node i = none ∧ t.node i = some empty ∧
    Get (handlers p.setup) t i (Assign.indexKey p.setup.index) (.object i) 3 (.normal (text p.inherited),u)

theorem inherited (ok : inheritValue p h = some u) : Inherited p h u := by
  obtain ⟨_,seen,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next =>
    obtain ⟨_,equal,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    rw [of_decide_eq_true (GeneratorMeta.guarded equal)] at seen
    exact ⟨_,_,rfl,rfl,h.allocate_fresh empty,h.node_allocate _,get_iff.mpr seen⟩
  next => cases tail

end JsProof.Test262.RegExpArrayWatcher
