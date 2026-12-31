import Test262IntlTemporalOverlap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

namespace JsProof.Test262.IntlTemporalOverlap.Witness
open Objects
open Intl.TemporalOverlap
open Intl.Options (ascii)
open IntlTemporalEra (Form)
open Values (Text)

-- A small consistency check for the data contract. Neither the proof
-- nor the host uses this artificial alphabet as English locale data.
def wide (r : Request) : Bool := match r.plan.source with
  | .base _ => true
  | _ => false

def entries (b : Bool) : List Intl.DatePlain.Entry :=
  [⟨.literal,ascii (if b then "ab" else "a")⟩]

def serialized (pair b : Bool) : Text :=
  ascii ("[{\"type\":\"literal\",\"value\":\"" ++ (if b then "ab" else "a") ++
    (if pair then "\",\"source\":\"shared\"}]" else "\"}]"))

def display (m : Form) (b : Bool) : Text :=
  if m.parts then serialized m.range b else Intl.DatePlain.render (entries b)

theorem sized (m) : (display m false).length < (display m true).length := by
  rcases m with ⟨r,p⟩
  cases r <;> cases p <;> decide +kernel

theorem encoded (m b) : Encodes m (entries b) (display m b) := by
  rcases m with ⟨r,p⟩
  cases p with
  | false => rfl
  | true =>
    change Serialized r (entries b) (serialized r b)
    refine ⟨((image r (entries b)).allocate (Reviver.root 0 (.object 2))).2,
      JSONWrite.start_iff.mp ?_⟩
    cases r <;> cases b <;> kernel_rfl

theorem possible (m) : Nonempty (Service m) := by
  refine ⟨⟨⟨fun r => display m (wide r)⟩,fun r => entries (wide r),?_,?_⟩⟩
  · exact fun r _ => ⟨by change 1 ≤ 4096; decide,encoded _ _⟩
  · exact ⟨sized _,sized _,sized _⟩

end JsProof.Test262.IntlTemporalOverlap.Witness
#print axioms JsProof.Test262.IntlTemporalOverlap.Witness.possible
