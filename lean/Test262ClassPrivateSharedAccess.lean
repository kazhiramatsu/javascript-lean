import Test262ClassPrivateSharedInstall

/-!
A private method reference denotes the original function object, not
a fresh bound function. For the two public getters, ordinary descriptor
search supplies the selected closure and the receiver is the instance.
A plain method call obtains the same private reference through its code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def value : Slot → Option V
  | .method fn => some (.object fn)
  | .field d => some (.primitive d)
  | _ => none

def direct (h : World) (a : Address) : Option V := (Classes.findSlot h a).bind value

def Direct (h : World) (a : Address) (v : V) :=
  ∃ s, Classes.findSlot h a = some s ∧ value s = some v

def code (h : World) (fn i : ObjectId) : Option V := do
  let c ← Classes.lookup fn h.extra.functions
  let ⟨none,.read .self label⟩ := c.body | none
  direct h ⟨i,c.owner,label⟩

def dispatch (other : Calls Memory) : Calls Memory := fun fn receiver args h =>
  match receiver,args with
  | .object i,[] =>
    match code h fn i with
    | some v => (.normal v,h)
    | none => other fn receiver args h
  | _,_ => other fn receiver args h

def via (h : World) (i : ObjectId) (k : Key) : Option V := do
  let some ⟨_,.accessor (some fn) ..⟩ ← search h i k h.nodes.length | none
  code h fn i

def Via (h : World) (i : ObjectId) (k : Key) (v : V) :=
  ∃ j fn setter e c,
    Search h i k h.nodes.length (some ⟨j,.accessor (some fn) setter e c⟩) ∧
    code h fn i = some v

def exposed (h : World) (i : ObjectId) : Option V := do
  let fn ← Classes.publicMethod h i "getPrivateMethod"
  code h fn i

def Exposed (h : World) (i : ObjectId) (v : V) :=
  ∃ fn, Classes.publicMethod h i "getPrivateMethod" = some fn ∧ code h fn i = some v

variable {h : World} {a : Address} {v : V} {fn i : ObjectId} {k : Key}

theorem direct_iff : direct h a = some v ↔ Direct h a v := by
  constructor
  · intro ok
    exact unpack ok
  · rintro ⟨_,slot,result⟩
    exact repack slot result

theorem Direct.read (ok : Direct h a v) : CompoundPrivate.read h a = some (.normal v,h) := by
  obtain ⟨s,slot,result⟩ := ok
  cases s <;> cases result
  · exact CompoundPrivate.read_data slot
  · exact CompoundPrivate.read_method slot

theorem Direct.method (ok : Direct h a (.object fn)) :
    Classes.findSlot h a = some (.method fn) := by
  obtain ⟨s,slot,result⟩ := ok
  cases s <;> cases result
  exact slot

theorem code_iff : code h fn i = some v ↔
    ∃ closure label, Classes.lookup fn h.extra.functions = some closure ∧
      closure.body = {result := .read .self label} ∧
      Direct h ⟨i,closure.owner,label⟩ v := by
  constructor
  · intro ok
    obtain ⟨closure,bound,rest⟩ := unpack ok
    split at rest
    · rename_i label valid
      exact ⟨closure,label,bound,valid,direct_iff.mp rest⟩
    · cases rest
  · rintro ⟨closure,label,closed,body,read⟩
    unfold code
    exact repack closed (by rw [body];exact direct_iff.mpr read)

theorem via_iff : via h i k = some v ↔ Via h i k v := by
  constructor
  · intro ok
    obtain ⟨hit,found,rest⟩ := unpack ok
    split at rest
    · exact ⟨_,_,_,_,_,search_iff.mpr found,rest⟩
    · cases rest
  · rintro ⟨_,_,_,_,_,search,read⟩
    exact repack search.run read

theorem Via.get (ok : Via h i k v) (other : Calls Memory) :
    Get (dispatch other) h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨j,id,s,e,c,found,read⟩ := ok
  have called : dispatch other id (.object i) [] h = (.normal v,h) := by
    rw [dispatch,read]
  refine ⟨_,found,?_⟩
  rw [← called]
  exact .getter

theorem exposed_iff : exposed h i = some v ↔ Exposed h i v := by
  constructor
  · intro ok
    exact unpack ok
  · rintro ⟨_,fn,read⟩
    exact repack fn read

theorem Exposed.private (ok : Exposed h i v) :
    ∃ a : Address, a.receiver = i ∧ CompoundPrivate.read h a = some (.normal v,h) := by
  obtain ⟨_,_,read⟩ := ok
  obtain ⟨c,label,_,_,held⟩ := code_iff.mp read
  exact ⟨_,rfl,held.read⟩
end JsProof.Test262.ClassPrivateShared
