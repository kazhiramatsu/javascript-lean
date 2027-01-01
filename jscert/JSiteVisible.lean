import JSiteExecution
import JSiteEntry
import JSiteRepair
import JSiteAbort

/-!
For propagation through a complete corrected execution tree we only need
clean inputs at the root, a parser contract, and an ES5 restriction on
values in four kinds of conversion requests. None of these requirements
inspects the returned value. The restriction is vacuous on dirty requests,
so it cannot be used to assume a child input clean.
-/
namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Objects Values SiteModel
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

def Ordinary (v : E .t_value) : Prop :=
  ∀ k, v.val ≠ .val (.symbol k)

def Scope : Judgment → Prop
  | .expr _ _ e _ =>
    e.val.ok = true → ∀ v, e.val = (F.spec_to_boolean_1 v).val → Ordinary v
  | @Judgment.spec a _ _ e _ =>
    e.val.ok = true → a = .t_descriptor →
      ∀ (s : State) (v : E .t_value) (l : E .t_object_loc) (d : E .t_descriptor),
        (e.val = (F.spec_to_descriptor_1c_3 (F.out_ter_2 s v) l d).val ∨
         e.val = (F.spec_to_descriptor_2c_3 (F.out_ter_2 s v) l d).val ∨
         e.val = (F.spec_to_descriptor_4c_3 (F.out_ter_2 s v) l d).val) → Ordinary v
  | _ => True

theorem convert (v : E .t_value) (ok : v.val.ok = true) (plain : Ordinary v) :
    Fits (F.convert_value_to_boolean_1 v) := by
  obtain ⟨value,e⟩ := Stored.typed v.property ok
  have clean : [v.val].all T.ok = true := by simp [ok]
  cases value with
  | symbol i => exact False.elim (plain i e)
  | object i =>
    exact represented (k:="convert_value_to_boolean") r154 clean
      (by rw [e]; rfl) (flagRep true)
  | primitive d =>
    exact represented (k:="convert_value_to_boolean") r154 clean
      (by rw [e]; rfl) (flagRep d.truth)

theorem symbol_fault (v : E .t_value) (i) (eq : v.val = .val (.symbol i)) :
    (F.convert_value_to_boolean_1 v).val = .fault "convert_value_to_boolean" := by
  have rt := r154
  unfold route at rt
  change op {} "convert_value_to_boolean" [v.val] = _
  rw [eq]
  simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,List.length_nil,rt]
  <;> rfl

theorem permitted {v : E .t_value} (h : Fits (F.convert_value_to_boolean_1 v)) :
    Ordinary v := by
  intro i eq
  have ok := Rep.clean h
  rw [symbol_fault v i eq] at ok
  simp [T.ok] at ok

theorem scope_of_input {j : Judgment} (h : Invariant.InputOK j) : Scope j := by
  cases j with
  | javascript | prog | stat => exact trivial
  | expr s c e _ =>
    intro _ v eq
    change Invariant.At s.val c.val .t_ext_expr e.val at h
    rw [eq] at h
    exact permitted (entryBool s c v h)
  | @spec a s c e _ =>
    intro _ ty t v l d eq
    subst a
    change Invariant.At s.val c.val (.request .t_descriptor) e.val at h
    rcases eq with eq | eq | eq <;> rw [eq] at h
    · exact permitted (descriptorBool (.group27 .spec_to_descriptor_1c_3) r868 s c t v l d h)
    · exact permitted (descriptorBool (.group27 .spec_to_descriptor_2c_3) r871 s c t v l d h)
    · exact permitted (descriptorBool (.group27 .spec_to_descriptor_4c_3) r877 s c t v l d h)

/-- The two implementation-extension rules cannot run in this concrete model. -/
theorem disabled (x : E .t_prealloc) (h : holds (F.implementation_prealloc_1 x)) : False := by
  have ok := inputs "implementation_prealloc" [x.val] (positive h)
  have eq : (F.implementation_prealloc_1 x).val = no :=
    Invariant.compute_eq (k:="implementation_prealloc") r296 ok rfl
  have impossible : yes = no := (show _ = yes from h).symm.trans eq
  cases impossible

theorem abort_reply (a : Ty) (x : E (.request a)) (o : E .t_out)
    (h : F.out_of_ext_spec_1 x = F.Some_1 o) :
    (abnormal a o).val.ok = true := by
  have ok := (OutSelection.spec x o h).2.1
  simp [abnormal,T.ok,ok]

theorem combine {g : Judgment} (entry : Inputs g) (out : Output g) : defined g = true := by
  cases g <;> simp only [defined, Bool.and_eq_true]
  case javascript => exact ⟨entry,out⟩
  all_goals exact ⟨⟨⟨entry.1,entry.2.1⟩,entry.2.2⟩,out⟩

def Next (xs : List Judgment) : Prop := ∀ x ∈ xs, Inputs x

theorem noneReady : Next [] := by intro x mem; cases mem

theorem oneReady {a : Judgment} (h : Inputs a) : Next [a] := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact h

theorem twoReady {a b : Judgment} (h : Inputs a) (k : Inputs b) : Next [a,b] := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact oneReady k _ tail

def Hypotheses (xs : List Judgment) : Prop := ∀ x ∈ xs, Inputs x → Output x

theorem head {a : Judgment} {xs : List Judgment}
    (h : Hypotheses (a::xs)) : Inputs a → Output a := h _ (.head _)

theorem second {a b : Judgment} {xs : List Judgment}
    (h : Hypotheses (a::b::xs)) : Inputs b → Output b := h _ (.tail _ (.head _))

def Transfer (g : Judgment) (xs : List Judgment) : Prop :=
  Scope g → Inputs g → Hypotheses xs → Output g ∧ Next xs

end JsProof.JSCert.Typed.Total.Site.Visible
