import FlowProxyMatch

/-!
A state-dependent bridge to ObjectProxyForward. Only the handler reads
that the route actually demands need an interpretation. An intercepted
getter can mutate the store or revoke the proxy. Both machines still
use the target and handler captured before that lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Outcome)
open Objects.Proxies.Forward (Endpoint methodValue Lookup Reaches)

abbrev Get := Heap → Nat → Key → Option (Outcome Slots Val)

def select (m : Module) (get : Get) (name : Key) : Lookup Slots :=
  fun h handler =>
    (get h handler name).bind fun o =>
      o.bind fun v t => some (methodValue (enabled m) t v)

/-- The alignment obligation stops at a selected method or a thrown
completion. In particular, it says nothing about unreachable handlers. -/
def Aligned (sys : Machine) (m : Module) (get : Get) (name : Key) :
    Nat → World → Nat → Prop
  | 0,_,_ => True
  | n+1,s,i =>
    match links s.heap i with
    | .ordinary | .revoked => True
    | .live target handler =>
      Agrees sys (Act.readAt m handler name) s (get s.heap handler name) ∧
      ∀ h, select m get name s.heap handler = some (.normal none,h) →
        Aligned sys m get name n {s with heap := h} target

variable {sys : Machine} {m : Module} {get : Get} {name : Key}
  {s t : World} {i handler n : Nat} {out : Exit Endpoint}

theorem method_agrees
    (read : Agrees sys (Act.readAt m handler name) s (get s.heap handler name)) :
    Agrees sys (method m handler name) s (select m get name s.heap handler) := by
  unfold method select
  apply Agrees.chain (next := fun v h => some (methodValue (enabled m) h v)) read
  intro v h _
  apply Agrees.read
  have same : (methodValue (enabled m) h v).2 = h := by
    cases v with
    | object f => rw [methodValue]; split <;> rfl
    | primitive p => cases p <;> rfl
    | symbol => rfl
  generalize methodValue (enabled m) h v = result at same ⊢
  obtain ⟨a,u⟩ := result
  change u = h at same
  cases same
  exact Runs.done

theorem route_agrees (inputs : Aligned sys m get name n s i) :
    Agrees sys (route m name n i) s
      (Objects.Proxies.Forward.route links (select m get name) n s.heap i) := by
  induction n generalizing s i with
  | zero => exact Agrees.stops _
  | succ n ih =>
    rw [route]
    apply Agrees.read
    rw [Objects.Proxies.Forward.route]
    rw [Aligned] at inputs
    cases eq : links s.heap i <;> rw [eq] at inputs
    · exact Runs.done
    · exact Runs.done
    · rename_i target handler
      let next := fun (choice : Option Nat) (h : Heap) =>
        match choice with
        | none => Objects.Proxies.Forward.route links (select m get name) n h target
        | some f => some (.normal (.trap f handler target),h)
      apply Agrees.chain (next := next) (method_agrees inputs.1)
      intro choice h seen
      cases choice with
      | none => exact ih (inputs.2 h seen)
      | some f => exact Runs.done

theorem route_iff (inputs : Aligned sys m get name n s i) :
    Runs sys (route m name n i) s out t ↔
      ∃ a h cost, cost ≤ n ∧ Reaches links (select m get name) s.heap i cost (a,h) ∧
        out = lift a ∧ t = {s with heap := h} := by
  rw [(route_agrees inputs).iff]
  constructor
  · rintro ⟨a,h,found,rfl,rfl⟩
    obtain ⟨cost,enough,path⟩ := Objects.Proxies.Forward.route_iff.mp found
    exact ⟨a,h,cost,enough,path,rfl,rfl⟩
  · rintro ⟨a,h,cost,enough,path,rfl,rfl⟩
    exact ⟨a,h,path.run enough,rfl,rfl⟩

end JsProof.Flow.Proxy
