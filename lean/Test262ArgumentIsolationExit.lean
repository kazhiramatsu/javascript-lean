import Test262ArgumentIsolationInvoke

/-! A nested call gets a fresh argument object. On exit it restores the caller's environment and preserves heap changes. Of all the lexical writes in the admitted bodies, only an unshadowed assignment to p can affect the caller. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

def restore (m child : Frame) : Frame :=
  let h := child.heap
  {m with heap := {h with extra:={h.extra with locals:=m.heap.extra.locals}}}

def leave (publish : Bool) (m child : Frame) : Option Frame := do
  let t := restore m child
  if !publish then return t
  let _ ← DescriptorScripts.lookup m.heap "p"
  let value ← DescriptorScripts.lookup child.heap "p"
  return {t with heap := DescriptorScripts.bindName t.heap "p" value}

theorem restore_own (m child : Frame) (x : String) :
    DescriptorScripts.lookup (restore m child).heap x = DescriptorScripts.lookup m.heap x ∧
    (restore m child).heap.nodes = child.heap.nodes ∧ (restore m child).id = m.id :=
  ⟨rfl,rfl,rfl⟩

theorem silent (m child : Frame) : leave false m child = some (restore m child) := rfl

theorem exported {m child t} (ok : leave true m child = some t) :
    DescriptorScripts.lookup t.heap "p" = DescriptorScripts.lookup child.heap "p" ∧
    DescriptorScripts.lookup t.heap "arguments" = DescriptorScripts.lookup m.heap "arguments" ∧
    t.id = m.id ∧ t.heap.nodes = child.heap.nodes := by
  change (DescriptorScripts.lookup m.heap "p" >>= fun _ =>
    DescriptorScripts.lookup child.heap "p" >>= fun v =>
      some { (restore m child) with heap := DescriptorScripts.bindName (restore m child).heap "p" v }) =
        some t at ok
  obtain ⟨_,_,tail⟩ := unpack ok
  obtain ⟨v,h,tail⟩ := unpack tail
  cases tail
  exact ⟨h.symm,rfl,rfl,rfl⟩

theorem arguments_restored {publish m child t} (ok : leave publish m child = some t) :
    DescriptorScripts.lookup t.heap "arguments" = DescriptorScripts.lookup m.heap "arguments" := by
  cases publish with
  | false => cases ok;rfl
  | true => exact (exported ok).2.1

end JsProof.Test262.ArgumentIsolation
