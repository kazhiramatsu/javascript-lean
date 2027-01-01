import JSiteTypedStatements

/-!
A clean string sort denotes an actual list of code units. This shape
property makes no claim about the spelling selected by number formatting
or about in-range indices in the substring operation.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem unitString (u : List Nat) : Stable .t_string (units u) := fun _ => ⟨u,rfl⟩

theorem constantString {k : String} (r : route k 0 = some (k,0,"text")) :
    Produces k [] .t_string := by
  intro _ args
  cases args
  intro ok
  exact Rep.form (Site.literalRep r ok)

theorem joinedString {k : String} (r : route k 2 = some (k,2,"compute"))
    (effect : ∀ u v, compute {} k [units u,units v] = some (units (u ++ v))) :
    Produces k [.t_string,.t_string] .t_string := by
  apply binary r
  intro x y first second hx hy
  obtain ⟨u,rfl⟩ := first hx
  obtain ⟨v,rfl⟩ := second hy
  rw [effect]
  exact unitString _

theorem clippedString : Produces "string_sub" [.t_string,.t_int,.t_int] .t_string := by
  apply typedTriple r989
  intro x i n unitsOf start amount hx hi hn
  obtain ⟨u,rfl⟩ := unitsOf hx
  obtain ⟨a,rfl⟩ := start hi
  obtain ⟨b,rfl⟩ := amount hn
  exact unitString ((u.drop a.toNat).take b.toNat)

theorem primitiveString (d : Values.Datum) : Stable .t_string (toStr d) := by
  cases d <;> exact unitString _

theorem coercedString : Produces "convert_prim_to_string" [.t_prim] .t_string := by
  apply unary r153
  intro x prim ok
  obtain ⟨d,rfl⟩ := prim ok
  exact primitiveString d

theorem formattedString : Produces "JsNumber.to_string" [.t_number] .t_string := by
  apply unary r64
  intro x number ok
  obtain ⟨n,rfl⟩ := number ok
  exact primitiveString (.number n)

theorem truthString : Produces "convert_bool_to_string" [.t_bool] .t_string := by
  apply unary r149
  intro x bool ok
  obtain ⟨b,rfl⟩ := bool ok
  exact primitiveString (.flag b)

set_option backward.match.sparseCases true in
theorem propertyString : Produces "string_of_propname" [.t_propname] .t_string := by
  apply unary r988
  intro p prop ok
  obtain ⟨d,eq⟩ := (prop ok).2
  have operation : compute {} "string_of_propname" [p] = some (toStr d) := by
    have action : syntaxOps {} "string_of_propname" [p] = some (toStr d) := by
      change (match p.atN 0 with
        | .val (.primitive v) => some (toStr v)
        | _ => none) = some (toStr d)
      rw [eq]
    unfold compute
    rw [action]
    rfl
  rw [operation]
  exact primitiveString d

theorem classString : Produces "object_class_" [.t_object] .t_string := by
  apply unary r331
  intro x object ok
  obtain ⟨_,u,_,rfl,_⟩ := object ok
  exact unitString u

theorem referenceString : Produces "ref_name" [.t_ref] .t_string := by
  apply unary r463
  intro x ref ok
  obtain ⟨_,u,_,rfl⟩ := ref ok
  exact unitString u

theorem namedType : Produces "typeof_value" [.t_state,.t_value] .t_string := by
  apply binary r1004
  intro s x _ _ _ _
  exact unitString _

theorem methodName : Produces "method_of_preftype" [.t_preftype] .t_string := by
  apply unary r309
  intro x _ _
  exact unitString _

end JsProof.JSCert.Typed.Stored
