import Test262RegExpReceiverBody

/-! A successful run starts with var declaration instantiation and
executes the whole loop including the final done request. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReceiver
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method primitive Rejects)
open SpeciesMeta (Family World root base fnProto symbol sees seen refers)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open Values (Datum)

def ops : Indexed.Ops Unit := Indexed.plain ⟨base,Family.array.proto⟩

def run (p : Program) : Option World := do
  let h ← GlobalVar.introduce root initial (key p.name)
  let w ← create h p
  Indexed.walk ops (action p) p.values w

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ h w t, (∀ strict, GlobalVar.Introduced root strict initial (key p.name) h) ∧
    Created h p w ∧ Indexed.Walk ops (Assertion p) p.values w t ∧ run p = some t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run p with
  | none => rw [result] at ok; cases ok
  | some t =>
    have ran := result
    obtain ⟨h,placed,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨w,made,steps⟩ := Assign.bind_some_iff.mp rest
    exact ⟨h,w,t,GlobalVar.introduced placed,created made,
      Indexed.walked (fun hit => assertion hit) steps,result⟩

end JsProof.Test262.RegExpReceiver
