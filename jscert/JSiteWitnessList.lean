import JSiteWitnessShape

/-!
A required witness cannot be introduced indirectly by an option or
projection. An option with a required payload is necessarily clean and
has the exact layout used by unsome_default. For arbitrary lists we only
track members, including in branches where append returns an error.
-/
namespace JsProof.JSCert.Typed.Witness
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {a b : Ty} {k : String} {xs : List T} {x y z : T}

theorem pairRule : Carries "," [a,b] (.pair a b) := by
  intro _ args
  cases args with
  | cons _ hx rest =>
    cases rest with
    | cons _ hy rest =>
      cases rest
      apply nodeCase (xs:=[_,_]) r42 (by intro bad; contradiction)
      intro u v eq
      cases eq
      exact ⟨hx,hy⟩

theorem noneRule : Carries "None" [] (.opt a) := by
  apply pureResult
  apply nodeCase (xs:=[]) r69 (fun _ => rfl)
  exact ⟨fun _ => .inl rfl,fun _ mem => nomatch mem⟩

theorem someRule : Carries "Some" [a] (.opt a) := by
  intro _ args
  cases args with
  | @cons _ elem _ _ _ hx rest =>
    cases rest
    apply nodeCase (xs:=[elem]) r70
    · intro req
      simp [clean (a:=a) req hx]
    · refine ⟨fun _ => .inr ⟨_,rfl⟩,?_⟩
      intro y el
      cases List.mem_singleton.mp el
      exact hx

theorem defaultRule : Carries "unsome_default" [a,.opt a] a := by
  intro _ args
  cases args with
  | @cons _ d _ _ _ hd tail =>
    cases tail with
    | @cons _ o _ _ _ ho rest =>
      cases rest
      apply computeCase (xs:=[d,o]) r1013
      · intro req
        simp [clean req hd,clean (a:=.opt a) req ho]
      · intro _
        change Preserved a (o.orElseV d)
        unfold T.orElseV
        split
        · exact hd
        · rename_i notAbsent
          unfold T.atN
          cases val : o.args[0]? with
          | some v => exact ho.2 v (List.mem_of_getElem? val)
          | none =>
            apply rejected
            cases active : required a
            · rfl
            · rcases ho.1 active with rfl | ⟨v,rfl⟩
              · exact False.elim (notAbsent rfl)
              · cases val

theorem listRule (parts : ∀ y ∈ xs, Preserved a y) : Preserved (.seq a) (ls xs) :=
  ⟨fun _ _ => ⟨_,rfl⟩,parts⟩

theorem nilRule : Carries "nil" [] (.seq a) := by
  apply pureResult
  apply computeCase (xs:=[]) r321 (fun _ => rfl)
  exact fun _ => listRule (xs:=[]) (fun _ p => nomatch p)

theorem consRule : Carries "::" [a,.seq a] (.seq a) := by
  intro _ args
  cases args with
  | @cons _ x _ _ _ hx rest =>
    cases rest with
    | @cons _ t _ _ _ ht rest =>
      cases rest
      apply computeCase (xs:=[x,t]) r47 (by intro bad; contradiction)
      intro _
      apply listRule (xs:=x :: t.args)
      intro y p
      rcases List.mem_cons.mp p with rfl | p
      · exact hx
      · exact ht.2 _ p

theorem snocRule : Carries "&" [.seq a,a] (.seq a) := by
  intro _ args
  cases args with
  | @cons _ t _ _ _ ht rest =>
    cases rest with
    | @cons _ x _ _ _ hx rest =>
      cases rest
      apply computeCase (xs:=[t,x]) r38 (by intro bad; contradiction)
      intro _
      apply listRule (xs:=t.args ++ [x])
      intro y p
      rcases List.mem_append.mp p with p | p
      · exact ht.2 _ p
      · cases List.mem_singleton.mp p
        exact hx

theorem appendRule (r : route k 2 = some (k,2,"compute"))
    (eval : ∀ u v, compute {} k [ls u,ls v] = some (ls (u ++ v))) :
    Carries k [.seq a,.seq a] (.seq a) := by
  cases status : covered a with
  | false => exact skipResult (a:=.seq a) status
  | true =>
    intro _ args
    cases args with
    | @cons _ x _ _ _ hx rest =>
      cases rest with
      | @cons _ y _ _ _ hy rest =>
        cases rest
        apply computeCase (xs:=[x,y]) r (by intro bad; contradiction)
        intro ok
        obtain ⟨u,rfl⟩ := hx.1 status (Site.first ok)
        obtain ⟨v,rfl⟩ := hy.1 status (Site.first (Site.rest ok))
        rw [eval]
        apply listRule (xs:=u ++ v)
        intro val mem
        rcases List.mem_append.mp mem with left | right
        · exact hx.2 val left
        · exact hy.2 val right

end JsProof.JSCert.Typed.Witness
