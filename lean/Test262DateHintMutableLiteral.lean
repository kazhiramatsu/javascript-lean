import Test262DateHintMutableBodies

/-! Own concise methods on a plain object and a later independent
Date allocation. No conversion depends on a particular current time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

def literal (i : ObjectId) : Object :=
  (({prototype:=some 7} : Object).put (key "toString") (.fresh (.object (i+1)))).put
    (key "valueOf") (.fresh (.object (i+2)))

def plain (s : State) (text value : Datum) : State :=
  let i := s.next
  let t := ((s.fresh (literal i)).fresh fn).fresh fn
  let u := (t.register (i+1) (.constant text)).register (i+2) (.constant value)
  {u with receiver:=i}

structure Plain (s : State) (text value : Datum) (t : State) : Prop where
  built : t = plain s text value
  fresh : s.heap.node t.receiver = none
  receiver : t.heap.node t.receiver = some (literal t.receiver)
  textFn : t.heap.node (t.receiver+1) = some fn
  valueFn : t.heap.node (t.receiver+2) = some fn
  first : t.methods (t.receiver+1) = some (.constant text)
  second : t.methods (t.receiver+2) = some (.constant value)
  toStringSlot : IntrinsicOwn.Reads t.heap t.receiver Conversion.toStringKey (.object (t.receiver+1))
  valueOfSlot : IntrinsicOwn.Reads t.heap t.receiver Conversion.valueOfKey (.object (t.receiver+2))

theorem plainCreated (s : State) (text value : Datum) :
    Plain s text value (plain s text value) := by
  let r := s.next
  let u := s.fresh (literal r)
  let w := u.fresh fn
  have one : u.heap.node r = some (literal r) := s.heap.node_allocate _
  have two : w.heap.node (r+1) = some fn := by
    have inc : u.heap.nodes.length = r+1 := by
      change (s.heap.nodes ++ [_]).length = _
      rw [List.length_append];rfl
    rw [← inc]
    exact u.heap.node_allocate _
  have three : (w.fresh fn).heap.node (r+2) = some fn := by
    have inc : w.heap.nodes.length = r+2 := by
      change ((s.heap.nodes ++ [_]) ++ [_]).length = _
      rw [List.length_append,List.length_append];rfl
    rw [← inc]
    exact w.heap.node_allocate _
  have fresh := Heap.allocate_preserves (Heap.allocate_preserves one fn) fn
  refine ⟨rfl,s.heap.allocate_fresh (literal r),fresh,Heap.allocate_preserves two fn,three,?_,?_,
    fun _ => ⟨_,Search.own fresh rfl,.data⟩,fun _ => ⟨_,Search.own fresh rfl,.data⟩⟩
  · change (if r+2 = r+1 then _ else if r+1 = r+1 then _ else _) = _
    rw [ite_eq_right (Nat.succ_ne_self _),ite_eq_left rfl]
  · change (if r+2 = r+2 then _ else _) = _
    rw [ite_eq_left rfl]

def makeDate (s : State) :=
  {s.fresh (DateRealm.plain DateHintRealm.realm) with receiver:=s.next}

def empty (s : State) : World Unit := ⟨s.heap,fun _ => none⟩

def withClock (s : State) (now : Reading) : World Unit :=
  ⟨s.heap,fun i => if i = s.receiver then some (.finite now.milliseconds) else none⟩

theorem dateCreated {s : State} (ok : required s.heap 0 (key "prototype") (.object 1) = true)
    (now : Reading) :
    DateRealm.Created DateHintRealm.realm (empty s) (.finite now.milliseconds)
      (makeDate s).receiver (withClock (makeDate s) now) := by
  obtain ⟨fresh,node,slot,pres⟩ := (empty s).pushed (DateRealm.plain DateHintRealm.realm)
    (some (.finite now.milliseconds))
  exact ⟨rfl,requiredRead ok,fresh,rfl,⟨node,slot,now.valid⟩,pres⟩

end JsProof.Test262.DateHintMutable
