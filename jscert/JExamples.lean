import JOrdinary
import CoreSlice

namespace JsProof.JSCert.Ordinary
open Objects
def readOnly : Calls Unit := fun _ _ _ h => (.typeError,h)
def name : Key := .string []
def value : Objects.Value := .primitive (.flag true)
def fixture (d : Descriptor) : Heap Unit :=
  ⟨[{prototype := some 1},{properties := [(name,d)]}],()⟩

theorem inherited :
    JSGet (fixture (.fresh value)) 0 name (.normal value,fixture (.fresh value)) := by
  apply fromExecutable (call := readOnly) (fuel := 2) (by rfl)
  intro hit h
  have fixed : Search (fixture (.fresh value)) 0 name 2 (some ⟨1,.fresh value⟩) :=
    search_iff.mpr rfl
  rw [h.deterministic fixed]
  exact True.intro

theorem absent :
    JSGet (fixture (.fresh value)) 0 (.symbol 0) (.normal .undef,fixture (.fresh value)) := by
  apply fromExecutable (call := readOnly) (fuel := 2) (by rfl)
  intro hit h
  have fixed : Search (fixture (.fresh value)) 0 (.symbol 0) 2 none := search_iff.mpr rfl
  rw [h.deterministic fixed]
  exact True.intro

theorem noGetter :
    JSGet (fixture (.accessor none none true true)) 0 name
      (.normal .undef,fixture (.accessor none none true true)) := by
  apply fromExecutable (call := readOnly) (fuel := 2) (by rfl)
  intro hit h
  have fixed : Search (fixture (.accessor none none true true)) 0 name 2
      (some ⟨1,.accessor none none true true⟩) := search_iff.mpr rfl
  rw [h.deterministic fixed]
  exact True.intro

theorem readSlice {S : Type} {call : Calls S} {h : Heap S} {i k ans}
    (e : CoreSlice.Eval call h (.read i k (.object i)) ans)
    (ok : ∀ hit, Search h i k h.nodes.length hit →
      CallsOK call h (.object i) (hit.map Found.descriptor)) :
    JSGet h i k ans := by
  cases e with
  | get r => exact liftGet r ok
end JsProof.JSCert.Ordinary
