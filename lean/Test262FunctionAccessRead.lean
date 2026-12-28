import Test262FunctionAccessForms

/-!
The reified program is an untrusted proposal. Complete parsing checks the Script, strictness obligations, and agreement between the dynamic body and the recovered test. A string creating a loop must be paired with the explicit call. The empty strict body is required for an outside query.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii)
open Values (Text)
open AnnexEval (Reader message)
open AsyncFromSync (take start finish numberToken textToken)

def interior : Program → Option (Text × Option Field)
  | .exercise (.dynamic _ s) k (.enumerate true) => some (s,some k)
  | .exercise (.dynamic _ s) .. => some (s,none)
  | _ => none

def verifyNested (p : Program) : Option Unit :=
  match interior p with
  | none => some ()
  | some (s,x) => guard (dynamic s = some x)

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← statement ts | none
  guard (admits m p)
  verifyNested p
  pure p

structure Linked (m : Mode) (ts : Tokens) (p : Program) : Prop where
  complete : statement ts = some (p,[])
  allowed : admits m p = true
  argument : ∀ text probe, interior p = some (text,probe) → checkedBody text probe

theorem linked {m ts p} (ok : read m ts = some p) : Linked m ts p := by
  obtain ⟨⟨q,t⟩,found,ok⟩ := unpack ok
  cases t with
  | cons => cases ok
  | nil =>
    obtain ⟨_,okMode,ok⟩ := unpack ok
    obtain ⟨_,valid,eq⟩ := unpack ok
    cases eq
    refine ⟨found,GeneratorMeta.guarded okMode,?_⟩
    intro s k hx
    rw [verifyNested,hx] at valid
    exact dynamic_sound (ScopeEval.allowed valid)

end JsProof.Test262.FunctionAccess
