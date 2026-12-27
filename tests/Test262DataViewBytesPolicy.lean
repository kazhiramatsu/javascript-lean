import Test262DataViewBytes
import Test262Reflexivity

/-! The host may choose different NaN payloads. Reject observably
ambiguous reads and allow a genuine floating read of the NaN itself. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewBytes.Policy
open Objects DataViews

def span : Span := ⟨7,3,4,false⟩
def store : Update := ⟨span,.float32,0x7fc00000,true⟩
def other (_ : Update) := 0x7fc00001

theorem payloads :
    Admits Update.word [store] ∧ Admits other [store] ∧
    span.read (replay Update.word [store]) ≠ span.read (replay other [store]) := by
  refine ⟨?_,?_,by decide⟩
  all_goals
    intro w seen
    cases seen with
    | head =>
      constructor
      · intro bad;cases bad
      · intro _;rfl
    | tail _ absent => cases absent

theorem committed :
    inspect span .float32 [store] = some (.primitive (.number .nan)) ∧
    inspect span .uint32 [store] = none ∧
    inspect {span with little := true} .float32 [store] = none ∧
    inspect {span with width := 1} .uint8 [store] = none ∧
    inspect {span with start := 7} .uint32 [store] = some (.primitive (.number .posZero)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem raw : checked r#"var d=new DataView(new ArrayBuffer(4));d.setFloat32(0,NaN);assert.sameValue(d.getUint32(0),0x7fc00000);"# = some false := by kernel_rfl

theorem reversed : checked r#"var d=new DataView(new ArrayBuffer(4));d.setFloat32(0,NaN);assert.sameValue(d.getFloat32(0,true),0);"# = some false := by kernel_rfl

theorem mixed : checked r#"var d=new DataView(new ArrayBuffer(4));d.setFloat32(0,NaN);d.setUint8(1,0);assert.sameValue(d.getFloat32(0),NaN);"# = some false := by kernel_rfl

theorem alias : checked r#"var b=new ArrayBuffer(4);var d=new DataView(b);var u=new Uint8Array(b);d.setFloat32(0,NaN);assert.sameValue(u[0],127);"# = some false := by kernel_rfl

theorem written : checked r#"var d=new DataView(new ArrayBuffer(4));d.setFloat32(0,NaN);d.setUint32(0,42);assert.sameValue(d.getUint32(0),42);"# = some false := by kernel_rfl

theorem noStore : checked r#"var d=new DataView(new ArrayBuffer(4));assert.sameValue(d.getUint32(0),0);"# = some false := by kernel_rfl

theorem missing : checked r#"var d=new DataView(new ArrayBuffer(4));d.setUint32(0,unknown);assert.sameValue(d.getUint32(0),0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Policy

#print axioms JsProof.Test262.DataViewBytes.Policy.payloads
#print axioms JsProof.Test262.DataViewBytes.Policy.committed
#print axioms JsProof.Test262.DataViewBytes.Policy.raw
#print axioms JsProof.Test262.DataViewBytes.Policy.reversed
#print axioms JsProof.Test262.DataViewBytes.Policy.mixed
#print axioms JsProof.Test262.DataViewBytes.Policy.alias
#print axioms JsProof.Test262.DataViewBytes.Policy.written
#print axioms JsProof.Test262.DataViewBytes.Policy.noStore
#print axioms JsProof.Test262.DataViewBytes.Policy.missing
