import FlowClassHomeAlias

/-! String extraction forwards this without boxing. Only a missing string brand allocates and throws an error from the captured method's realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def extract (r : Ref) (v : V) : Code Output := .read fun h =>
  match BoxedBrand.unbox r.member.native.family h.extra v with
  | some d => .done (.normal (.primitive (r.member.native.result d)))
  | none =>
    let (i,t) := h.allocate (errorNode r.origin)
    .write t (.done (.throwValue (.object i)))

theorem extract_effect (r v h) : effect (extract r v) h = some (invoke r h v) := by
  rw [extract,effect,invoke,BoxedBrand.invoke]
  cases BoxedBrand.unbox r.member.native.family h.extra v <;> rfl

theorem branded {d v} (actual : BoxedBrand.ThisValue r.member.native.family h.extra v d) :
    Runs machine (extract r v) h (.normal (.primitive (r.member.native.result d))) h := by
  rw [Flow.Linear.runs_iff,extract_effect,invoke,BoxedBrand.branded actual]

theorem unbranded {v}
    (missing : ∀ d, ¬BoxedBrand.ThisValue r.member.native.family h.extra v d) :
    Runs machine (extract r v) h (.throwValue (.object h.nodes.length)) (h.allocate (errorNode r.origin)).2 := by
  have no : BoxedBrand.invoke r.member.native h.extra v [] = .typeError :=
    BoxedBrand.rejected_iff.mpr missing
  rw [Flow.Linear.runs_iff,extract_effect,invoke,no]
  rfl

theorem borrowed_error (r : Ref) (o : Object) :
    let h := world o
    ∃ i t, Runs machine (extract r (.object receiver)) h (.throwValue (.object i)) t ∧
      h.node i = none ∧ Runs machine (getId i "constructor" (error r.origin) 2) t () t := by
  obtain ⟨_,fresh,read⟩ := thrown o none r.origin
  refine ⟨_,_,?_,fresh,Flow.Linear.runs_iff.mpr (read_effect read)⟩
  rw [Flow.Linear.runs_iff,extract_effect,StringHome.unbranded]
  rfl

end JsProof.Test262.StringMethod.HomeFlow
