import Test262AsyncPromiseCapabilityReadEmpty
import Test262AsyncPromiseCapabilityReadAny
import Test262AsyncPromiseCapabilityReadRace

/-!
Operators and bindings alone select the profile branch. The parser consumes every token and permits no further input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
def readFile : Reader File
  | ts@(⟨.word "let",_⟩ :: _) => readAny ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "thrown",_⟩ :: _) => readEmpty ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "createBadPromise",_⟩ :: _) => readDerived ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "value",_⟩ :: _) => readCustom ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "self",_⟩ :: _) => readRaceSelf ts
  | ts => readResolveSelf ts

def parse (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  return f

theorem parse_iff {ts : Tokens} {f : File} :
    parse ts = some f ↔ readFile ts = some (f,[]) := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil => cases ok; exact read
  · intro read
    rw [read]
    rfl

end JsProof.Test262.AsyncPromiseCapability
