import Test262LiteralKeysObserve

/-!
Identity checks on abrupt property names, complete own-key enumeration and ordered reads of each corresponding data property. The final value in a computed data property is read from the store returned by converting its name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
def raisedHere (strict gen : Bool) : Option Result := do
  let (.raised (.object id),t) ← start strict (initial {})
    [.put .raise (.method gen),.finish true] | none
  let o ← t.node id
  guard t.extra.methods.isEmpty
  pure ⟨t,[.truth (o.prototype == some testErrorProto && t.extra.errors == [id])]⟩

theorem error_identity (strict gen : Bool) :
    ∃ r id, raisedHere strict gen = some r ∧
      r.heap.extra.methods = [] ∧ r.heap.extra.visible = .undef ∧
      r.heap.extra.errors = [id] ∧ r.heap.node id = some {prototype := some testErrorProto} ∧
      r.probes = [.truth true] :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def counters : Nat → List Instr
  | 0 => []
  | n+1 => .put .increment .increment :: counters n

theorem built_in_order {strict h i n out} (ok :
    Scans strict i h (counters n ++ [.publish,.finish false]) (.completed .undef,out)) :
    out.extra.counter = h.extra.counter + 2*n ∧ out.extra.visible = .object i := by
  induction n generalizing h with
  | zero =>
    cases ok with
    | published tail => cases tail; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases ok with
    | put p tail =>
      obtain ⟨count,visible⟩ := ih tail
      obtain ⟨_,_,changed,_⟩ := counter_order p
      rw [changed,Nat.add_assoc,Nat.add_comm 2] at count
      rw [Nat.mul_succ]
      exact ⟨count,visible⟩

def slots (h : Store) (i : ObjectId) : List Key → List Reading → Option (List Probe)
  | [],[] => some []
  | .string s::rest,r::rs => do
    let v ← LiteralMethod.value h i (.string s)
    pure (.same (text s) (text r.whereKey):: .same v (num r.whereValue)::(← slots h i rest rs))
  | _,_ => none

theorem slots_length {h i keys rows probes} (ok : slots h i keys rows = some probes) :
    keys.length = rows.length ∧ probes.length = 2 * rows.length := by
  induction keys generalizing rows probes with
  | nil => cases rows <;> cases ok; exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    cases rows with
    | nil => cases k <;> cases ok
    | cons r rs =>
      cases k with
      | symbol => cases ok
      | string s =>
        obtain ⟨_,_,ok⟩ := unpack ok
        obtain ⟨_,done,ok⟩ := unpack ok
        cases ok
        obtain ⟨same,n⟩ := ih done
        simp only [List.length_cons,same,n,Nat.mul_succ,and_self]

def ordered (strict : Bool) (n count want : Nat) (rows : List Reading) : Option Result := do
  let h ← exposeNow strict (initial {counter := n}) (counters count)
  let i ← stored h
  let o ← h.node i
  let keys := o.ownKeys
  let checks ← slots h i keys rows
  pure ⟨h,.same (num keys.length) (num want)::checks⟩

def convertedKey (strict : Bool) (old newValue name expected : Text) : Option Result := do
  let (id,h) := (initial {shared := text old}).allocate fresh
  let t ← install h id (ascii "toString") .ordinary strict (.coerce newValue name)
  let t ← exposeNow strict t [.put (.object id) .shared]
  let observed ← LiteralMethod.value t (← stored t) (key "p")
  pure ⟨t,[.same observed (text expected)]⟩

theorem converted_later {strict old newValue name expected r}
    (ok : convertedKey strict old newValue name expected = some r) :
    ∃ id u i t value,
      install ((initial {shared := text old}).allocate fresh).2 id
        (ascii "toString") .ordinary strict (.coerce newValue name) = some u ∧
      property strict (u.allocate fresh).2 i (.object id) .shared = some (.normal (),t) ∧
      r.heap = (finish (publish t i) i false).2 ∧
      LiteralMethod.value r.heap i (key "p") = some value ∧
      r.probes = [.same value (text expected)] := by
  obtain ⟨u,added,ok⟩ := unpack ok
  obtain ⟨h,obtained,ok⟩ := unpack ok
  obtain ⟨_,ran,exit⟩ := unpack obtained
  obtain ⟨⟨c,t⟩,filled,done⟩ := unpack ran
  cases c with
  | normal =>
    cases done
    cases exit
    obtain ⟨i,seen,ok⟩ := unpack ok
    obtain ⟨v,got,ok⟩ := unpack ok
    cases ok
    cases seen
    exact ⟨_,_,_,_,_,added,filled,rfl,got,rfl⟩
  | typeError => cases done
  | throwValue => cases done; cases exit

end JsProof.Test262.LiteralKeys
