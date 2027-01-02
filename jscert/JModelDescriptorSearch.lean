import JModelDescriptorStop

/-!
Freeze enumerable keys once and visit them until the first match.
A symbol does not bind the cursor. A successful string match updates
the flag in the same store before leaving the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DescriptorControl
open Test262 Test262.Descriptors
open DescriptorScripts (V Store Action Statement)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper range : Bool}
  {a : DescriptorScripts.Action} {actions prior tail : List DescriptorScripts.Action}
  {src : String}

open DescriptorFlow (Probe Walk assign found Searches)
open Objects (Key)
variable {q : Probe} {names : List Key}

def walk (q : Probe) : List Key → Code Unit
  | [] => .done ()
  | .symbol _ :: tail => walk q tail
  | .string s :: tail =>
    if s == q.needle then commit (found q s)
    else follow (commit (assign q s)) (walk q tail)

theorem walk_iff : Runs sys (walk q names) h () t ↔ Walk q h names t := by
  rw [← DescriptorFlow.walk_iff]
  induction names generalizing h with
  | nil => exact Runs.done_iff.trans (and_iff_right rfl)
  | cons k ks ih =>
    cases k with
    | symbol => exact ih
    | string s =>
      rw [walk,DescriptorFlow.walk]
      cases s == q.needle with
      | true => exact commit_iff
      | false =>
        change Runs sys (follow _ _) _ _ _ ↔ _
        rw [follow_iff]
        constructor
        · rintro ⟨_,one,more⟩
          cases commit_iff.mp one
          exact ih.mp more
        · intro hit
          exact ⟨_,commit_iff.mpr rfl,ih.mpr hit⟩

def search (q : Probe) : Code Unit :=
  supply (fun s => DescriptorScripts.lookup s q.flag) fun _ =>
  supply (fun s => DescriptorScripts.lookup s q.receiverName) fun v =>
  supply (fun s => DescriptorScripts.receiver s v) fun id =>
  supply (fun s => DescriptorScripts.keys s id [] s.nodes.length) (walk q)

theorem search_iff : Runs sys (search q) h () t ↔ Searches h q t := by
  rw [search,supply_iff]
  constructor
  · rintro ⟨old,flag,next⟩
    obtain ⟨v,base,more⟩ := supply_iff.mp next
    obtain ⟨i,receiver,rest⟩ := supply_iff.mp more
    obtain ⟨ks,keys,run⟩ := supply_iff.mp rest
    exact ⟨old,v,i,ks,flag,base,receiver,keys,walk_iff.mp run⟩
  · rintro ⟨old,v,i,ks,flag,base,receiver,keys,run⟩
    exact ⟨old,flag,supply_iff.mpr ⟨v,base,supply_iff.mpr ⟨i,receiver,supply_iff.mpr
      ⟨ks,keys,walk_iff.mpr run⟩⟩⟩⟩

theorem nodes_unchanged (ran : Runs sys (search q) h () t) : t.nodes = h.nodes := by
  obtain ⟨_,_,_,_,_,_,_,_,w⟩ := search_iff.mp ran
  exact DescriptorFlow.nodes_unchanged w

theorem leave {s : Values.Text} (hit : (s == q.needle) = true) (suffix : List Key) :
    Runs sys (walk q (.string s :: suffix)) h () t ↔ found q s h = t := by
  rw [walk_iff,← DescriptorFlow.walk_iff,DescriptorFlow.hit_stops q h suffix hit]

end JsProof.JSCert.Registered.DescriptorControl
