import ObjectStringMatchAllNull
import Test262StringFlags

/-! The receiver conversion, allocation and internal source projection
are shared by the native iterator and user-overridden symbol calls.
A user method is fetched from the new object after initialization. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchCreation
open Objects
open Strings.MatchCreation (Input Source)
open Values (Text)
open StringFlags (create getter ops literal original prototype)
open PrimitiveHome (key)

structure Created where
  id : ObjectId
  subject : Text
  source : Text
  realm : StringFlags.Realm

def flags : Text := [103]

def start (r : StringFlags.Realm) (v : Objects.Value) (arg : Input) : Option Created := do
  if Strings.nullish v then none else
  let (.normal s,h) ← Strings.toText (ops r.scope).strings r.heap v | none
  let (i,t) := create {r with heap := h} flags
  return ⟨i,s,arg.source,t⟩

structure Allocated (arg : Input) (r : StringFlags.Realm) (x : Created) : Prop where
  created : create r flags = (x.id,x.realm)
  fresh : r.heap.node x.id = none
  obj : x.realm.heap.node x.id = some literal
  prototype : literal.prototype = some StringFlags.prototype
  valid : StringFlags.legal flags = true
  brand : original x.realm.scope x.id = some flags
  pattern : x.source = arg.source
  sourceOk : Source (ops x.realm.scope).strings x.realm.heap arg
  lastIndex : Get (getter x.realm.scope) x.realm.heap x.id (key "lastIndex") (.object x.id) 1
    (.normal (.primitive (.number .posZero)),x.realm.heap)

theorem allocated (r : StringFlags.Realm) (s : Text) (arg : Input) :
    Allocated arg r ⟨(create r flags).1,s,arg.source,(create r flags).2⟩ := by
  have fresh := StringFlags.fresh r flags
  exact ⟨rfl,fresh.1,fresh.2.1,rfl,rfl,fresh.2.2.1,rfl,Strings.MatchCreation.source ..,
    _,.own fresh.2.1 fresh.2.2.2.1,.data⟩

structure Launched (r : StringFlags.Realm) (v : Objects.Value) (arg : Input) (x : Created) : Prop where
  method : StringEdition.Listed .matchAll
  fallback : ∀ ed, Strings.Protocol.Executed ed (ops r.scope) (arg.request v) r.heap
    (.normal none,r.heap)
  converted : Text.Representable x.subject ∧ ∃ h,
    Strings.Coerced (ops r.scope).strings r.heap v .string StringScripts.codec.asText
        (.normal x.subject,h) ∧ Allocated arg {r with heap := h} x

theorem launched (ok : start r v arg = some x) : Launched r v arg x := by
  rw [start] at ok
  split at ok
  next => cases ok
  next eligible =>
    obtain ⟨_,converted,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next s h =>
      cases tail
      exact ⟨StringEdition.listed _,Strings.MatchCreation.fallback
          (Bool.eq_false_iff.mpr eligible) _ _ _,
        Strings.representable converted,h,Strings.coerce_iff.mp converted,allocated ..⟩
    next => cases tail

def method (x : Created) :=
  get (getter x.realm.scope) x.realm.heap x.id StringFlags.matchingKey (.object x.id) 3

theorem method_iff : method x = some out ↔
    Get (getter x.realm.scope) x.realm.heap x.id StringFlags.matchingKey (.object x.id) 3 out :=
  get_iff.symm

end JsProof.Test262.StringMatchCreation
