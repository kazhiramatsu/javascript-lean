import Test262TemporalOptionalCompute
import Test262TemporalLeapRead

/-!
A plain time bag with no time fields is rejected only after all six
reads. Assignment looks through the ordinary prototype before creating
a fresh data property. It changes the existing object while preserving
every node that preceded that object's allocation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeRetry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op)
open TemporalTypes (Part Bag Made Stored Access Clean Global TypeErrorInfo)
open TemporalText (Bound Expect Returned)
open GeneratorMeta (V key ascii)
open TemporalLeap (Entered Copies)

def minutes (n : Int) : Bag := [(.minute,.int n)]

variable {S : Type} {w t u m z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {b : Option Fixture} {a : Attempt} {i j : ObjectId} {n : Int}
  {strict helpers : Bool} {v : Payload} {out : ISO.Result}

structure Empty (r : Realm) (w : World S) (j : ObjectId) : Prop where
  plain : Stored r [] j w
  read : Access w j [] TemporalTypes.timeKeys .proceed
  absent : ∀ k, k ∈ TemporalTypes.timeKeys → TemporalTypes.Seen w j k none
  missing : TemporalOptional.required .time [] = false

theorem empty (clean : Clean r w) (held : Stored r [] j w) : Empty r w j :=
  ⟨held,TemporalTypes.access held clean rfl,fun k _ => held.read clean k,rfl⟩

structure Assigned (r : Realm) (j : ObjectId) (n : Int) (u z : World S) : Prop where
  changed : ∀ call, Objects.Set call u.heap j Part.minute.key (TemporalTypes.Atom.int n).value
    (.object j) 2 (.normal true,z.heap)
  sameSlots : z.internal = u.internal
  stored : Stored r (minutes n) j z

theorem assign (n : Int) (clean : Clean r u) (fresh : w.heap.node j = none)
    (ext : w.extendsHeap u) (held : Stored r [] j u) :
    ∃ z, Assigned r j n u z ∧ w.extendsHeap z := by
  let value := TemporalTypes.build r (minutes n)
  let z := {u with heap := u.heap.setNode j value}
  obtain ⟨_,base,last,absent⟩ := clean
  refine ⟨z,⟨?_,rfl,Heap.node_setNode held.1 value,held.2⟩,ext.1,?_⟩
  · intro call
    exact ⟨_,.parent held.1 rfl rfl (.missing base (absent .minute) last),
      .absent (.create held.1 rfl rfl)⟩
  · intro k o seen
    have ne : k ≠ j := by intro eq; rw [eq,fresh] at seen; cases seen
    obtain ⟨same,slot⟩ := ext.2 _ _ seen
    exact ⟨(Heap.node_setNode_other _ ne value).trans same,slot⟩

open TemporalInvalid.Example in
theorem possible (s : Site) : ∃ r e, ∃ w : World Unit, Global r e s w ∧ Clean r w := by
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  let start := (world s).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ s (start.push {} none) :=
    ⟨(live s).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clean realm (world s) := ⟨{},rfl,rfl,fun _ => rfl⟩
  exact ⟨_,_,_,g,clean.preserved (World.append pres later)⟩

end JsProof.Test262.TemporalTimeRetry
