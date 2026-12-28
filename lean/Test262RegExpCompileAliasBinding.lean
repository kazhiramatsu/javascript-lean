import Test262RegExpRecompile

/-! Script declarations reserve own data properties before the first
initializer. Assignments resolve the left side before evaluation and
then require the original writable binding at the final PutValue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileAlias
open Objects
open RegExpRecompile (Machine)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open StringScripts (getter)

def declare : Machine → List String → Option Machine
  | m,[] => some m
  | m,k :: xs => do
    let h ← GlobalVar.introduce globalId m.heap (key k)
    declare {m with heap := h} xs

inductive Declared : Machine → List String → Machine → Prop where
  | done : Declared m [] m
  | next : (∀ s, GlobalVar.Introduced globalId s m.heap (key k) h) →
      Declared {m with heap := h} ks t → Declared m (k :: ks) t

theorem declared (ok : declare m ks = some t) : Declared m ks t := by
  induction ks generalizing m with
  | nil => cases ok;exact .done
  | cons k ks ih =>
    rw [declare] at ok
    obtain ⟨_,introVar,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (GlobalVar.introduced introVar) (ih rest)

def current (m : Machine) (k : String) : Option Objects.Value := do
  let o ← m.heap.node globalId
  let .data v true true false ← o.own (key k) | none
  return v

def Current (m : Machine) (k : String) (v : Objects.Value) :=
  ∃ o, m.heap.node globalId = some o ∧ o.own (key k) = some (TopLevel.varProperty v)

theorem located (ok : current m k = some v) : Current m k v := by
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,data,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next hit => cases done;exact ⟨o,found,data⟩
  next => cases done

def reference (m : Machine) (k : String) : Option ObjectId := do
  let .object i ← current m k | none
  if (RegExpBirth.lookup k i).check m.heap then some i else none

def Read (m : Machine) (k : String) (i : ObjectId) :=
  Current m k (.object i) ∧ (RegExpBirth.lookup k i).Read m.heap

theorem read (ok : reference m k = some i) : Read m k i := by
  obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object j =>
    dsimp only at done
    split at done
    next path => cases done;exact ⟨located hit,RegExpMatch.Lookup.read path⟩
    next => cases done
  | _ => cases done

def put (m : Machine) (k : String) (old : Objects.Value) (i : ObjectId) : Option Machine := do
  let h ← GlobalVar.write globalId m.heap (key k) old (.object i)
  return {m with heap := h}

def Put (m : Machine) (k : String) (old : Objects.Value) (i : ObjectId) (t : Machine) :=
  (∀ strict, GlobalVar.Assigned globalId getter strict m.heap (key k) old (.object i) t.heap) ∧
  t.slots = m.slots ∧ ∀ j, j ≠ globalId → t.heap.node j = m.heap.node j

theorem put_ok (ok : put m k old i = some t) : Put m k old i t := by
  obtain ⟨h,change,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨GlobalVar.assigned getter change,rfl,fun _ ne => RegExpCell.frame change ne⟩

end JsProof.Test262.RegExpCompileAlias
