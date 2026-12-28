import Test262KeyedExtrasCreate

/-!
Successful evaluation under the empty-source-only policy works for
every policy permitting the single call actually present in the code.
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

def run (host : Host) (s : State) : Action → Option State
  | .plain c => KeyedRequest.run s c
  | .create p => invoke host s p

def actions (host : Host) (s : State) : List Action → Option State
  | [] => some s
  | c::cs => do actions host (← run host s c) cs

inductive Executed (host : Host) : State → List Action → State → Prop
  | nil : Executed host s [] s
  | plain : KeyedRequest.Step s t c → Executed host t cs z → Executed host s (.plain c::cs) z
  | create : Invoked host s p t → Executed host t cs z → Executed host s (.create p::cs) z

theorem action_sound {s z : State} {code : List Action} {host other : Host}
    (ok : actions host s code = some z) (allow : other [] [] false = true) :
    Executed other s code z := by
  induction code generalizing s with
  | nil => cases ok;exact .nil
  | cons act _ ih =>
    obtain ⟨_,first,more⟩ := unpack ok
    cases act with
    | plain => exact .plain (KeyedRequest.step_iff.mp first) (ih more)
    | create =>
      obtain ⟨_,_,_,_,_,_,_,owner,selection,key,build,rest⟩ := invoke_sound first
      exact .create ⟨_,_,_,_,_,_,_,owner,selection,key,created_with build allow,rest⟩ (ih more)

def forms (code : List Action) : Option Unit := do
  let _ ← actions emptyOnly {} code
  return ()

def Generated (code : List Action) :=
  ∃ z, ∀ host : Host, host [] [] false = true → Executed host {} code z

theorem forms_sound {code : List Action} (ok : forms code = some ()) : Generated code := by
  obtain ⟨_,ran,_⟩ := unpack ok
  exact ⟨_,fun _ permit => action_sound ran permit⟩
end JsProof.Test262.KeyedExtras
