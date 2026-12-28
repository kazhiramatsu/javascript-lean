import Test262KeyIteration
import ObjectEnumerateMembershipShape
import Test262IntrinsicOwnMaterialize
import ObjectDelete

/-! A result array is a fresh ordinary Array with writable slots.
A saved property descriptor is another object. It is never replaced
by a deferred read of the result array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeySequence
open Objects
open KeyIteration (V World text read write owns)
open Values (Text Datum)

structure Frame where
  heap : World
  source : ObjectId
  result : ObjectId
  locals : List (String × V) := []

def Frame.save (s : Frame) (x : String) (v : V) : Frame :=
  {s with locals := (x,v)::s.locals}

inductive Expression where
  | slot (name : Text)
  | typed (index : Nat)
  | equalText (index : Nat) (name : Text)
  | own (name : Text)
  | localName (x : String)
  | property (x : String) (name : Text)
  | present (x : String) (name : Text)
  deriving Repr, Lean.ToExpr

def flag (b : Bool) := Objects.Value.primitive (.flag b)

def typeName : V → Option V
  | .primitive .undef => some (text (Assignments.ascii "undefined"))
  | .primitive (.text _) => some (text (Assignments.ascii "string"))
  | .primitive (.number _) => some (text (Assignments.ascii "number"))
  | _ => none

def expression (s : Frame) : Expression → Option V
  | .slot name => read s.heap s.result (.string name)
  | .typed n => do typeName (← read s.heap s.result (Assign.indexKey n))
  | .equalText n name => do
    return flag (decide ((← read s.heap s.result (Assign.indexKey n)) = text name))
  | .own name => some (flag (owns s.heap s.result (.string name)))
  | .localName x => s.locals.lookup x
  | .property x name => do
    let .object i ← s.locals.lookup x | none
    read s.heap i (.string name)
  | .present x name => do
    let .object i ← s.locals.lookup x | none
    return flag (owns s.heap i (.string name))

def capture (s : Frame) (x : String) (name : Text) : Option Frame := do
  let (.normal (.object i),t) ←
    IntrinsicOwn.getOwnDescriptor s.heap s.result KeyIteration.root (.string name) | none
  return ({s with heap := t} : Frame).save x (.object i)

theorem captured {s : Frame} {o : Object} {name : Text} {d : Descriptor}
    (node : s.heap.node s.result = some o) (own : o.own (.string name) = some d)
    (x : String) :
    ∃ i h, capture s x name = some (({s with heap := h} : Frame).save x (.object i)) ∧
      IntrinsicOwn.Fresh s.heap h KeyIteration.root i d ∧ i ≠ s.result := by
  obtain ⟨i,h,eq,made⟩ := IntrinsicOwn.returned node own KeyIteration.root
  exact ⟨i,h,by rw [capture,eq]; rfl,made,made.distinct node⟩

def overwrite (s : Frame) (n : Nat) (v : Text) : Option Frame := do
  let k := Assign.indexKey n
  guard (owns s.heap s.result k)
  let t ← write s.heap s.result k (text v)
  return {s with heap := t}

theorem writes {s t : Frame} {n v} (ok : overwrite s n v = some t) :
    owns s.heap s.result (Assign.indexKey n) = true ∧
      Objects.Set KeyIteration.invoke s.heap s.result (Assign.indexKey n) (text v)
        (.object s.result) s.heap.nodes.length (.normal true,t.heap) ∧ t.locals = s.locals := by
  rw [overwrite] at ok
  obtain ⟨hit,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,step,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨hit,KeyIteration.write_iff.mp step,rfl⟩

def erase (s : Frame) (n : Nat) : Option Frame := do
  let (.normal true,t) ← Deletion.remove s.heap s.result (Assign.indexKey n) | none
  return {s with heap := t}

theorem erases {s t : Frame} {n} (ok : erase s n = some t) :
    Deletion.Removed s.heap s.result (Assign.indexKey n) (.normal true,t.heap) ∧
      t.locals = s.locals := by
  rw [erase] at ok
  obtain ⟨⟨c,_⟩,step,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal b => cases b <;> cases done; exact ⟨Deletion.remove_iff.mp step,rfl⟩
  | _ => cases done

end JsProof.Test262.KeySequence
