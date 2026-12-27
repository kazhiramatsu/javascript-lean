import Test262LiveRun

/-!
Check each source independently, then evaluate the exact graph. The
certificate uses the same parser and execution relation as sound.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleLive
def Reads (fs : List Modules.File) (us : Graph) : Prop :=
  ∀ acc, List.mapM.loop Parse.one fs acc = some (acc.reverse ++ us)

theorem read_nil : Reads [] [] := by
  intro acc
  rw [List.mapM.loop,List.append_nil]
  rfl

theorem prepend_parse {f u fs us} (head : Parse.one f = some u)
    (rest : Reads fs us) : Reads (f :: fs) (u :: us) := by
  intro acc
  rw [List.mapM.loop,head]
  change List.mapM.loop Parse.one fs (u :: acc) = _
  rw [rest,List.reverse_cons,List.append_assoc]
  rfl

theorem staged {entry : Modules.File} {rest us}
    (names : Modules.distinct ((entry::rest).map Modules.File.name) = true)
    (parsed : Reads (entry :: rest) us)
    (executed : (complete us entry.name).isSome = true) : Pass (entry::rest) := by
  have graph : Parse.graph (entry::rest) = some us := by
    unfold Parse.graph
    rw [names]
    exact parsed []
  apply sound
  unfold check replay
  change ((Parse.graph (entry :: rest) >>= _).isSome = true)
  rw [graph]
  exact executed
end JsProof.Test262.ModuleLive
