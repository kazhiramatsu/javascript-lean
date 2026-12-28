import Test262KeyedExtrasWeak

/-!
The loop variable is fresh and its sole value occurrence in each
request is the current primitive element. The remaining diagnostic
interpolates only typeof on that binding. A distinct final request
uses a registered symbol. compareArray on the resulting dense log
and an empty dense literal is exactly emptiness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

def Invalid.make (p : Invalid) :=
  Cmd.bind .mutableVar p.owner (.base (.construct (.direct .weakMap) .omit))

def Invalid.keys (p : Invalid) := p.inputs.map Leaf.literal ++ [.intern p.registered]

def rejectAll (x : String) (s : StoreLog) : List Leaf → Option StoreLog
  | [] => some s
  | e::es => do rejectAll x (← attempt x s e) es

inductive RejectedAll (x : String) : StoreLog → List Leaf → StoreLog → Prop
  | nil : RejectedAll x s [] s
  | more : Rejected x s e t → RejectedAll x t es z → RejectedAll x s (e::es) z

def invalid (p : Invalid) : Option Unit := do
  let s ← KeyedRequest.run {} p.make
  let z ← rejectAll p.owner ⟨s,[]⟩ p.keys
  guard z.log.isEmpty

def Disallowed (p : Invalid) :=
  ∃ s z, KeyedRequest.Step {} s p.make ∧ RejectedAll p.owner ⟨s,[]⟩ p.keys z ∧ z.log = []

theorem rejected_all {s z : StoreLog} {x : String} {es : List Leaf}
    (ok : rejectAll x s es = some z) : RejectedAll x s es z := by
  induction es generalizing s with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := unpack ok
    exact .more (attempted first) (ih rest)

theorem unchanged {s z : StoreLog} {x : String} {es : List Leaf}
    (ok : RejectedAll x s es z) : z.log = s.log := by
  induction ok with
  | nil => rfl
  | more first _ ih => exact ih.trans first.1

theorem invalid_sound {p : Invalid} (ok : invalid p = some ()) : Disallowed p := by
  obtain ⟨_,start,more⟩ := unpack ok
  obtain ⟨_,ran,_⟩ := unpack more
  have rejected := rejected_all ran
  exact ⟨_,_,KeyedRequest.step_iff.mp start,rejected,unchanged rejected⟩
end JsProof.Test262.KeyedExtras
