import Test262AsyncPromiseFinallyReadReuse
import Test262AsyncPromiseFinallyReadCount
import Test262AsyncPromiseFinallyReadThunk

/-!
Both helper availability and full token consumption are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
def readFile : Reader File
  | ts@(⟨.word "Promise",_⟩ :: _) => readResolving ts
  | ts@(⟨.word "class",_⟩ :: ⟨.word "MyPromise",_⟩ :: _) => readReuse ts
  | ts@(⟨.word "class",_⟩ :: _) => readThunk true ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "count",_⟩ :: _) => readCount ts
  | ts => readThunk false ts

def parse (helpers : Bool) (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  guard (f.helper == helpers)
  return f

theorem parse_iff {helpers : Bool} {ts : Tokens} {f : File} :
    parse helpers ts = some f ↔ readFile ts = some (f,[]) ∧ f.helper = helpers := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil =>
      obtain ⟨checked,ok⟩ := AsyncPromiseIter.guardSome ok
      cases ok
      exact ⟨read,beq_iff_eq.mp checked⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    change (guard (f.helper == f.helper) >>= fun _ => some f) = some f
    cases f.helper <;> rfl

end JsProof.Test262.AsyncPromiseFinally
