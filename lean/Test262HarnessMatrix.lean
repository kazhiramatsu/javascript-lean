import Test262HarnessMatrixRead

/-!
Every parsed projection has an execution for every Boolean flag
triple. The count includes all eight checks in each call and follows
from the parsed lengths, with each helper linked to a fresh definition.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Complete p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,complete ok⟩

theorem sixty_four {p} (ok : Complete p) : p.rows.length * p.body.requests.length = 64 := by
  rw [ok.1.1,ok.1.2]

theorem covers_all {p} (ok : Complete p) (e w c : Bool) (q : Projection) (mem : q ∈ p.body.requests) :
    ∃ order d h s t, ⟨e,w,c,order⟩ ∈ p.rows ∧
      beginRow p.body ⟨e,w,c,order⟩ = (d,h) ∧ Step p.body d s q t := by
  obtain ⟨order,row,d,h,u,setup,trace⟩ := every_triple ok e w c
  obtain ⟨s,t,step⟩ := every_request trace q mem
  exact ⟨order,d,h,s,t,row,setup,step⟩

end JsProof.Test262.HarnessMatrix
