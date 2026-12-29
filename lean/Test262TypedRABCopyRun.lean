import Test262TypedRABCopyEffect
import Test262TypedRABCopyRead

/-!
Execute the statements of a block on the same backing store. A
caught exception retains the resize that caused the invalidation.
Restoring the length uses that post-state, even before a second hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open TypedArrays.Ranges (Request Runs live original copy25 copy26)
open TypedArrays.Ranges (Changed placed26)

def updated (s : Buffer) := Rule.linear.write 0 4 s

def step (r : Scenario) (s : Buffer) : Action → Option Buffer
  | .assign => do
    guard (Rule.linear.valid s.size 0 4)
    return updated s
  | .reset => some (s.after 4)
  | .throws q => do
    let .none ← classify r s q | none
    return r.after s
  | .returned q want => do
    let some c ← classify r s q | none
    let out := moved (r.after s) c
    guard (decide (values out = want))
    return out

inductive Step (r : Scenario) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Action → Buffer → Block → Prop where
  | assign : Writes e le .linear 0 4 s b t → Step r e le s b .assign (updated s) t
  | reset : Resize 0 b (4*e.bytes) true (true,t) → Step r e le s b .reset (s.after 4) t
  | throws : Classified r s q none → Hook r s e le b t →
      Step r e le s b (.throws q) (r.after s) t
  | returned : Classified r s q (some c) → Hook r s e le b t →
      Changed (tracking.view e) c t.data (live c (r.after s).size)
        (written e t c (r.after s).size).data →
      Observation (moved (r.after s) c) e le (written e t c (r.after s).size) want →
      Step r e le s b (.returned q want) (moved (r.after s) c) (written e t c (r.after s).size)

section
variable {r : Scenario} {e : Element} {le : Bool} {s u : Buffer} {b : Block}
  {a : Action} {xs : List Action}

theorem executed (ok : r.good = true) (image : Image e le s b) (hit : step r s a = some u) :
    ∃ t, Step r e le s b a u t ∧ Image e le u t := by
  cases a with
  | assign =>
    obtain ⟨_,valid,done⟩ := unpack hit
    cases done
    obtain ⟨_,writes,post⟩ :=
      IteratorStable.rewrite_cells (r:=.linear) (n:=4) (i:=0) image (guarded valid)
    exact ⟨_,.assign writes,post⟩
  | reset =>
    cases hit
    obtain ⟨_,changed,post⟩ := image.change (by decide : 4 ≤ 8)
    exact ⟨_,.reset changed,post⟩
  | throws q =>
    obtain ⟨out,path,rest⟩ := unpack hit
    cases out with
    | some => cases rest
    | none =>
      cases rest
      obtain ⟨_,hook⟩ := hooked ok image
      exact ⟨_,.throws (classified path) hook,hook.after⟩
  | returned q want =>
    obtain ⟨out,path,rest⟩ := unpack hit
    cases out with
    | none => cases rest
    | some c =>
      obtain ⟨_,agree,done⟩ := unpack rest
      cases done
      obtain ⟨_,hook⟩ := hooked ok image
      have same : values (moved (r.after s) c) = want := of_decide_eq_true (guarded agree)
      subst want
      have final := copied hook.after c
      exact ⟨_,.returned (classified path) hook (placed26 ..) (observed_all final),final⟩

end

def run (r : Scenario) (s : Buffer) : List Action → Option Buffer
  | [] => some s
  | a::rest => do run r (← step r s a) rest

inductive Trace (r : Scenario) (e : Element) (le : Bool) :
    Buffer → Block → List Action → Buffer → Block → Prop where
  | done : Trace r e le s b [] s b
  | next : Step r e le s b a u t → Image e le u t → Trace r e le u t xs y z →
      Trace r e le s b (a::xs) y z

variable {r : Scenario} {e : Element} {le : Bool} {s u : Buffer} {b : Block}
  {xs : List Action}

theorem traced (ok : r.good = true) (image : Image e le s b) (hit : run r s xs = some u) :
    ∃ t, Trace r e le s b xs u t ∧ Image e le u t := by
  induction xs generalizing s b with
  | nil => cases hit;exact ⟨_,.done,image⟩
  | cons x xs ih =>
    obtain ⟨_,one,rest⟩ := unpack hit
    obtain ⟨_,done,post⟩ := executed ok image one
    obtain ⟨_,more,final⟩ := ih post rest
    exact ⟨_,.next done post more,final⟩
end JsProof.Test262.TypedRABCopy
