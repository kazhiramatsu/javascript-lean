import Test262HarnessRestoreOrigin

/-!
The pinned helper only probes requested fields. The destructive
configurability check follows value, enumeration and write readback.
Restore reinstalls the saved own descriptor, including accessor identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)
open DescriptorScripts (verifyPresent supportedField valueAt checkEnumerable checkWritable
  checkConfigurable restore)

def verifyWith (s : Frame) (desc : Object) (undo : Bool) : Option Frame := do
  let d ← s.own
  let t ← verifyPresent s.h s.id s.name d desc undo
  guard (!t.extra.invalid)
  return {s with h := t}

def verify (s : Frame) (id : ObjectId) (undo : Bool) : Option Frame := do
  verifyWith s (← s.h.node id) undo

def Probed (s : Frame) (desc : Object) (undo : Bool) (t : Frame) : Prop :=
  ∃ original a b c d, s.own = some original ∧ desc.properties.all supportedField = true ∧
    valueAt s.h s.id s.name original desc = some a ∧
    checkEnumerable a s.id s.name original desc = some b ∧
    checkWritable b s.id s.name original desc = some c ∧
    checkConfigurable c s.id s.name original desc = some d ∧
    (if undo then restore d s.id s.name original = some t.h else t.h = d) ∧
    t.id = s.id ∧ t.name = s.name

theorem probed {s desc undo t} (ok : verifyWith s desc undo = some t) :
    Probed s desc undo t := by
  unfold verifyWith at ok
  obtain ⟨original,own,next⟩ := unpack ok
  obtain ⟨u,run,last⟩ := unpack next
  obtain ⟨_,_,eq⟩ := unpack last
  cases eq
  unfold verifyPresent at run
  obtain ⟨_,supported,afterFields⟩ := unpack run
  obtain ⟨a,first,afterValue⟩ := unpack afterFields
  obtain ⟨b,second,afterEnumerable⟩ := unpack afterValue
  obtain ⟨c,third,afterWritable⟩ := unpack afterEnumerable
  obtain ⟨d,fourth,afterConfigurable⟩ := unpack afterWritable
  refine ⟨original,a,b,c,d,own,guarded supported,first,second,third,fourth,?_,rfl,rfl⟩
  cases undo with
  | true => exact afterConfigurable
  | false =>
    cases afterConfigurable
    rfl

theorem verify_probes {s id undo t} (ok : verify s id undo = some t) :
    ∃ desc, s.h.node id = some desc ∧ Probed s desc undo t := by
  unfold verify at ok
  obtain ⟨desc,got,run⟩ := unpack ok
  exact ⟨desc,got,probed run⟩

theorem restored {s desc t} (ok : Probed s desc true t) :
    ∃ original prior, s.own = some original ∧
      restore prior s.id s.name original = some t.h := by
  obtain ⟨original,_,_,_,d,own,_,_,_,_,_,undo,_⟩ := ok
  exact ⟨original,d,own,undo⟩

end JsProof.Test262.HarnessRestore
