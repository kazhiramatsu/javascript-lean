import Test262KeyedRecordValues

/-!
Resolve each function through the prototype chain or its captured identity.
The argument still evaluates when the receiver is invalid. The brand check
then precedes every operation on the supplied set-like value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def locate (s : State) (op : Operation) : Option Unit :=
  KeyedTable.verifyRead s.heap (KeyedTable.proto .set) (key op.method.label) (.object (method op))

def Located (s : State) (op : Operation) :=
  ClassBoxed.Data s.heap (KeyedTable.proto .set) (key op.method.label) (.object (method op))

def aliasRead (s : State) (op : Operation) : Option Unit :=
  guard (decide (ObjectBox.lookup s.heap op.method.label = some (.object (method op))))

def callRead (s : State) (op : Operation) : Option Unit :=
  KeyedTable.verifyRead s.heap (method op) (key "call") (.object KeyedTable.callId)

def origin (s : State) (op : Operation) : Route → Option (V × State)
  | .direct x => do
    let i ← KeyedTable.bound s.data x
    KeyedTable.verifyRead s.heap i (key op.method.label) (.object (method op))
    return (.object i,s)
  | .prototype e => do locate s op;callRead s op;eval s e
  | .alias e => do aliasRead s op;callRead s op;eval s e

def Origin (s : State) (op : Operation) (v : V) (t : State) : Route → Prop
  | .direct x => ∃ i, ObjectBox.lookup s.heap x = some (.object i) ∧
      ClassBoxed.Data s.heap i (key op.method.label) (.object (method op)) ∧ v = .object i ∧ t = s
  | .prototype e => Located s op ∧
      ClassBoxed.Data s.heap (method op) (key "call") (.object KeyedTable.callId) ∧
      Evaluated s v t e
  | .alias e => ObjectBox.lookup s.heap op.method.label = some (.object (method op)) ∧
      ClassBoxed.Data s.heap (method op) (key "call") (.object KeyedTable.callId) ∧
      Evaluated s v t e

def rejects (s : State) (c : Call) : Option State := do
  let (self,t) ← origin s c.op c.route
  let (other,u) ← eval t c.other
  let (.typeError,h) ← Keyed.prepare ops (KeyedTable.slots u.data) u.heap self other | none
  return u.update h

def Rejected (s : State) (c : Call) (z : State) :=
  ∃ self t other u h, Origin s c.op self t c.route ∧ Evaluated t other u c.other ∧
    Keyed.prepare ops (KeyedTable.slots u.data) u.heap self other = some (.typeError,h) ∧
    z = u.update h

variable {s t z : State} {op : Operation} {r : Route} {v : V} {c : Call}

theorem locate_iff : locate s op = some () ↔ Located s op := KeyedTable.verify_iff

theorem alias_iff : aliasRead s op = some () ↔
    ObjectBox.lookup s.heap op.method.label = some (.object (method op)) := by
  constructor
  · intro ok;exact of_decide_eq_true (guarded ok)
  · intro eq;unfold aliasRead;rw [decide_eq_true eq];rfl

theorem call_iff : callRead s op = some () ↔
    ClassBoxed.Data s.heap (method op) (key "call") (.object KeyedTable.callId) :=
  KeyedTable.verify_iff

theorem origin_iff : origin s op r = some (v,t) ↔ Origin s op v t r := by
  cases r with
  | direct x =>
    constructor
    · intro ok
      obtain ⟨_,bound,ok⟩ := unpack ok
      obtain ⟨_,found,done⟩ := unpack ok
      cases done;exact ⟨_,KeyedTable.bound_iff.mp bound,KeyedTable.verify_iff.mp found,rfl,rfl⟩
    · rintro ⟨_,bound,found,rfl,rfl⟩
      exact repack (KeyedTable.bound_iff.mpr bound) (repack (KeyedTable.verify_iff.mpr found) rfl)
  | prototype _ =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,call,ok⟩ := unpack ok
      exact ⟨locate_iff.mp found,call_iff.mp call,eval_iff.mp ok⟩
    · rintro ⟨found,call,e⟩
      exact repack (locate_iff.mpr found) (repack (call_iff.mpr call) (eval_iff.mpr e))
  | alias _ =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,call,ok⟩ := unpack ok
      exact ⟨alias_iff.mp found,call_iff.mp call,eval_iff.mp ok⟩
    · rintro ⟨found,call,e⟩
      exact repack (alias_iff.mpr found) (repack (call_iff.mpr call) (eval_iff.mpr e))

theorem rejects_iff : rejects s c = some z ↔ Rejected s c z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,found,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,argument,ok⟩ := unpack ok
    obtain ⟨⟨result,_⟩,check,done⟩ := unpack ok
    cases result <;> cases done
    exact ⟨_,_,_,_,_,origin_iff.mp found,eval_iff.mp argument,check,rfl⟩
  · rintro ⟨_,_,_,_,_,found,argument,check,rfl⟩
    exact repack (origin_iff.mpr found) (repack (eval_iff.mpr argument) (repack check rfl))

theorem Rejected.cause (ok : Rejected s c z) :
    ∃ self t other u, Origin s c.op self t c.route ∧ Evaluated t other u c.other ∧
      ((Keyed.slot (KeyedTable.slots u.data) self ≠ some .set ∧ z = u) ∨
       ∃ i h, self = .object i ∧ KeyedTable.slots u.data i = some .set ∧
         Keyed.record ops u.heap other = some (.typeError,h) ∧ z = u.update h) := by
  obtain ⟨self,t,other,u,h,found,arg,bad,rfl⟩ := ok
  refine ⟨self,t,other,u,found,arg,?_⟩
  by_cases slot : Keyed.slot (KeyedTable.slots u.data) self = some .set
  · right
    cases self with
    | object i =>
      rw [Keyed.receiver_ok slot] at bad
      exact ⟨i,h,rfl,slot,bad,rfl⟩
    | _ => cases slot
  · left
    rw [Keyed.unsupported_receiver slot] at bad
    cases bad;exact ⟨slot,rfl⟩
end JsProof.Test262.KeyedRecord
