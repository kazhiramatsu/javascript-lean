import JModelProxyQuery

/-! State preservation is a theorem for the inert-lookup clients,
rather than a restriction on arbitrary proxy chains. Effectful
lookups can still use the general routing API. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransit
open Objects (Heap ObjectId Outcome Key Descriptor)
open Objects.Proxies (Direct Trapped)
open Objects.Proxies.Forward (Endpoint Links Lookup Enabled Reaches Dispatched)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
variable {S A B : Type} {h u t : Heap S} {i : ObjectId} {fuel : Nat}
variable {links : Links S} {lookup : Lookup S} {m : Select S}

def Fixed (x : Code S A) : Prop :=
  ∀ ⦃h a t⦄, Runs machine x h (.normal a) t → t = h

def Inert (fn : Objects.Calls S) : Prop :=
  ∀ f self args h, (fn f self args h).2 = h

theorem Fixed.next {p : Code S A} {q : A → Code S B}
    (first : Fixed p) (last : ∀ x, Fixed (q x)) : Fixed (Flow.ObjectEffect.next p q) := by
  intro h b t run
  obtain ⟨reply,u,hit,done⟩ := Runs.bind_iff.mp run
  cases reply with
  | normal a => exact (last a done).trans (first hit)
  | _ => cases done

theorem get_fixed {fn : Objects.Calls S} (clean : Inert fn) (k r i) :
    Fixed (get fn k r i) := by
  intro h a t run
  have hit := (get_iff fn k r i).mp run
  dsimp only [Objects.get] at hit
  obtain ⟨found,_,eq⟩ := Objects.Assign.map_some hit
  have same : ∀ d, (Objects.readDescriptor fn h r d).2 = h := by
    rintro (_|⟨_|_⟩)
    · rfl
    · rfl
    · rename_i g _ _ _
      cases g with
      | none => rfl
      | some f => exact clean f _ _ _
  exact (congrArg Prod.snd eq).symm.trans (same _)

theorem named_fixed (name : String) (i) : Fixed (named (S:=S) name i) := by
  unfold named selector
  apply Fixed.next (get_fixed (fun _ _ _ _ => rfl) _ _ _)
  intro v h a t run
  have hit := (decodes _ _).mp run
  dsimp only at hit
  have eq := congrArg Prod.snd (Option.some.inj hit)
  cases v with
  | primitive d => cases d <;> exact eq.symm
  | symbol => exact eq.symm
  | object f =>
    dsimp only [Objects.Proxies.Forward.methodValue] at eq
    cases pick : Test262.ProxyForward.eligibleTrap h f <;> rw [pick] at eq <;> exact eq.symm

theorem route_fixed (stable : ∀ i, Fixed (m i)) (links : Links S) (n i) :
    Fixed (route links m n i) := by
  induction n generalizing i with
  | zero => intro h a t run; cases run
  | succ n ih =>
    intro h a t run
    rw [route,Runs.read_iff] at run
    cases live : links h i <;> rw [live] at run
    · cases run; rfl
    · cases run
    · rename_i target handler
      obtain ⟨reply,u,hit,rest⟩ := Runs.bind_iff.mp run
      cases reply with
      | normal fn =>
        cases fn with
        | none => exact (ih target rest).trans (stable handler hit)
        | some f => cases rest; exact stable handler hit
      | _ => cases rest

theorem through_fixed {p : Base S A} {q : Trap S A}
    (stable : ∀ j, Fixed (m j)) (base : ∀ j, Fixed (p j))
    (trap : ∀ f owner target, Fixed (q f owner target)) (links : Links S) (n i) :
    Fixed (through links m p q n i) := by
  apply Fixed.next (route_fixed stable _ _ _)
  rintro (j|⟨f,owner,target⟩)
  · exact base _
  · exact trap _ _ _

end JsProof.JSCert.Registered.ProxyTransit
