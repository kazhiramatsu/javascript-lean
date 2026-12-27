import Test262AsyncGeneratorQueueClient
import Test262AsyncEdgeComplete

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
def parse (ts : Tokens) : Option Program := do
  let (decl,t) ← Read.declaration ts
  let (body,t) ← Read.programBody decl t
  let (scope,t) ← Read.scope decl t
  let (client,[]) ← Read.links scope ts.length t | none
  return ⟨scope,body,client⟩

theorem Read.nonempty {s : Scope} {n : Nat} {ts rest : Tokens} {xs : List Link}
    (ok : Read.links s n ts = some (xs,rest)) : xs ≠ [] := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [Read.links] at ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
    obtain ⟨⟨_,tail⟩,_,ok⟩ := AsyncEdge.bind_some ok
    dsimp only at ok
    cases h : Destructuring.Read.take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,
        .word "$DONE",.rp,.semi] tail with
    | some t =>
      rw [h] at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
      cases ok; intro bad; cases bad
    | none =>
      rw [h] at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨_,_,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
      cases ok; intro bad; cases bad

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) : p.links ≠ [] := by
  unfold parse at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨⟨_,rest⟩,source,ok⟩ := AsyncEdge.bind_some ok
  cases rest with
  | nil => cases ok; exact Read.nonempty source
  | cons => cases ok

end JsProof.Test262.AsyncGeneratorQueue
