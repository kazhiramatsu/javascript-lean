import ObjectIntlDateMirrorReject
import Test262JSONWriteHeap
import Test262Reflexivity

/-!
The diagnostic text evaluates JSON.stringify twice on the same options literal. Show the options survive stringification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open Values (Text)
open Options (ascii)
open JsProof.Test262
set_option maxHeartbeats 1300000

def Opt.json : Opt → Text
  | .matcher => ascii "{\"localeMatcher\":null}"
  | .zone => ascii "{\"timeZone\":\"invalid\"}"
  | .hour => ascii "{\"hour\":\"long\"}"
  | .format => ascii "{\"formatMatcher\":\"invalid\"}"


def original (b : Opt) : Heap Unit := ⟨[{},{},b.bag],()⟩
def output (b : Opt) := ((original b).allocate (Reviver.root 0 (.object 2))).2

structure Serialized (b : Opt) : Prop where
  start : JSONWrite.Starts (JSONWriteHeap.world (original b)) 2 {} 0 (original b) (.object 2)
    (.normal (some b.json),output b)
  unmodified : (output b).node 2 = some b.bag

theorem serialized (b) : Serialized b := by
  refine ⟨JSONWrite.start_iff.mp ?_,rfl⟩
  cases b <;> kernel_rfl

end JsProof.Objects.Intl.DateMirror
