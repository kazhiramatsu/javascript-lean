import JModelAssignArrayWrite

/-! In this realm a proxy can change key order, but a successful
read request cannot change the heap. The proxy lookup, forwarding
receiver and ordinary-target restriction are checked independently. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open Test262.ArrayAssignments (hooks Proxy)
open Objects.Proxies (Method Direct Trapped)
variable {A : Type} {j : ObjectId} {a : A}

theorem dispatch_normal {op : Method}
    {plain : Direct Test262.ArrayAssignments.State A}
    {trapped : Trapped Test262.ArrayAssignments.State A}
    (hit : Objects.Proxies.dispatch hooks op plain trapped h i = some (.normal a,t)) :
    plain h i = some (.normal a,t) ∨
      ∃ b : Proxy, h.extra.binding = some b ∧ i = b.proxy ∧ b.target ≠ b.proxy ∧
        ((op = .keys ∧ trapped h b.method b.handler b.target = some (.normal a,t)) ∨
          (op ≠ .keys ∧ plain h b.target = some (.normal a,t))) := by
  rw [Objects.Proxies.dispatch] at hit
  dsimp only [hooks] at hit
  cases binding : h.extra.binding with
  | none => rw [binding] at hit; exact .inl hit
  | some b =>
    rw [binding] at hit
    dsimp only at hit
    by_cases same : i = b.proxy
    · rw [ite_eq_left same] at hit
      dsimp only at hit
      by_cases nested : b.target = b.proxy
      · rw [ite_eq_left nested] at hit; cases hit
      rw [ite_eq_right nested,ite_eq_left (rfl : b.handler = b.handler)] at hit
      refine .inr ⟨_,rfl,same,nested,?_⟩
      cases op with
      | keys => exact .inl ⟨rfl,hit⟩
      | _ => exact .inr ⟨fun no => (by cases no),hit⟩
    · rw [ite_eq_right same] at hit
      exact .inl hit

theorem forwarded {op : Method}
    {plain : Direct Test262.ArrayAssignments.State A}
    {trapped : Trapped Test262.ArrayAssignments.State A}
    (ne : op ≠ .keys)
    (hit : Objects.Proxies.dispatch hooks op plain trapped h i = some (.normal a,t)) :
    ∃ base, plain h base = some (.normal a,t) := by
  rcases dispatch_normal hit with direct | ⟨b,_,_,_,⟨eq,_⟩|⟨_,direct⟩⟩
  · exact ⟨_,direct⟩
  · exact False.elim (ne eq)
  · exact ⟨_,direct⟩

theorem stationary {project : Object → A}
    (hit : (h.node j).map (fun o => (Objects.Completion.normal (project o),h)) =
      some (.normal a,t)) : h = t := by
  cases node : h.node j <;> rw [node] at hit <;> cases hit
  rfl

theorem own {d} (hit : methods.own h i k = some (.normal d,t)) : h = t := by
  have eq : Objects.Proxies.own hooks h i k = _ := hit
  rw [Objects.Proxies.own] at eq
  obtain ⟨_,hit⟩ := forwarded (by decide) eq
  exact stationary (project := fun o => o.own k) hit

theorem read {x} (hit : methods.read h i k = some (.normal x,t)) : h = t := by
  have eq : Objects.Proxies.get hooks invalid h i k (.object i) = _ := hit
  rw [Objects.Proxies.get] at eq
  obtain ⟨j,got⟩ := forwarded (by decide) eq
  dsimp only [Objects.get] at got
  cases located : Objects.search h j k h.nodes.length with
  | none => rw [located] at got; cases got
  | some found =>
    rw [located,Option.map_some] at got
    rcases d : found.map Objects.Found.descriptor with _|⟨_|_⟩ <;> rw [d] at got
    · cases got; rfl
    · cases got; rfl
    · rename_i g _ _ _
      cases g <;> cases got
      rfl

end JsProof.JSCert.Registered.ArrayTransfer
