import Test262RegExpInstanceStorageCode

/-! Cursor writes and partial descriptors. All descriptor literals
in this language have exactly one own data field and an unmodified
Object prototype. Their ToPropertyDescriptor input is represented by
the corresponding partial record with all omitted fields absent. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

def store (h : World) (i : ObjectId) (v : Objects.Value) : Option World := do
  let (.normal true,t) ← Objects.set getter h i lastKey v (.object i) 3 | none
  return t

theorem stored (ok : store h i v = some t) :
    Set getter h i lastKey v (.object i) 3 (.normal true,t) := by
  obtain ⟨⟨c,u⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal b =>
    cases b with
    | false => cases done
    | true => cases done; exact set_iff.mpr yes
  | _ => cases done

def holder (n : Nat) :=
  let b : StringScripts.Body := ⟨none,.give (.atom (.datum (.number (.ofNat n))))⟩
  StringScripts.Argument.object [(Conversion.valueOfKey,.method b)]

def capture (f : Frame) (n : Nat) : Option Frame := do
  let a ← f.current
  let (.object id,t) ← StringScripts.evaluate (holder n) f.heap | none
  let u ← store t a.id (.object id)
  return {f with heap := u,saved := some id}

def Captured (f : Frame) (n : Nat) (g : Frame) :=
  ∃ a id t, f.current = some a ∧
    StringScripts.evaluate (holder n) f.heap = some (.object id,t) ∧
    Set getter t a.id lastKey (.object id) (.object a.id) 3 (.normal true,g.heap) ∧
    g.saved = some id ∧ g.current = f.current

theorem captured (ok : capture f n = some g) : Captured f n g := by
  obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,t⟩,obj,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object id =>
    obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨a,id,t,ref,obj,stored set,rfl,rfl⟩
  | _ => cases rest

inductive Change where
  | value (arg : Operand)
  | writable (flag : Bool)
  deriving Repr, Lean.ToExpr

def Change.fields (f : Frame) : Change → Option Objects.Properties.Fields
  | .value arg => do return {value := some (← arg.resolve f)}
  | .writable flag => some {writable := some flag}

def define (f : Frame) (change : Change) : Option Frame := do
  let a ← f.current
  let fields ← change.fields f
  let fromObj ← f.heap.node a.id
  let updated ← Objects.Properties.define fromObj lastKey fields
  return {f with heap := f.heap.setNode a.id updated}

def Defined (f : Frame) (change : Change) (g : Frame) :=
  ∃ a fields origin updated, f.current = some a ∧ change.fields f = some fields ∧
    f.heap.node a.id = some origin ∧
    Objects.Properties.Applied origin lastKey fields updated ∧
    g = {f with heap := f.heap.setNode a.id updated} ∧ g.heap.node a.id = some updated

theorem defined (ok : define f change = some g) : Defined f change g := by
  obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fields,fromFields,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨updated,result,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,fields,o,updated,ref,fromFields,found,Objects.Properties.define_iff.mp result,
    rfl,Heap.node_setNode found _⟩

end JsProof.Test262.RegExpInstanceStorage
