import PackagePruneExec

/-!
A view keeps exactly the selected API rows in their original order,
including multiple names for the same function. Clients making requests
on the selected route see the same answers for any finite sequence.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

variable {keep : List String} {source : Image} {subpath : String} {a : API}
  {name x raw : String} {f : Function} {r : Request} {out : Completion} {tr : History}

private theorem filter_row (path : String) (route : String × String) (units : List SourceUnit) :
    (units.flatMap (namesFor route)).filter (fun a => decide (a.subpath = path)) =
      if decide (route.1 = path) then units.flatMap (namesFor route) else [] := by
  have uniform : ∀ a ∈ units.flatMap (namesFor route), a.subpath = route.1 := by
    intro a mem
    obtain ⟨u,_,hit⟩ := Rows.flattened mem
    unfold namesFor at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := Rows.mapped hit
      rfl
    · cases hit
  generalize units.flatMap (namesFor route) = rows at uniform ⊢
  induction rows with
  | nil => split <;> rfl
  | cons a rows ih =>
    rw [List.filter_cons,uniform a (.head _),ih (fun b m => uniform b (.tail _ m))]
    split <;> rfl

theorem view_api :
    (view source subpath keep).api = selected source subpath := by
  change surface (source.routes.filter (fun r => decide (r.1 = subpath))) source.units =
    (surface source.routes source.units).filter _
  unfold surface
  induction source.routes with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append,
      filter_row,← ih]
    split
    · rw [List.flatMap_cons]
    · rfl

theorem view_mem :
    a ∈ (view source subpath keep).api ↔ a ∈ source.api ∧ a.subpath = subpath := by
  rw [view_api,selected_iff]

theorem view_dispatch :
    dispatch (view source subpath keep) subpath name = dispatch source subpath name := by
  rw [dispatch,dispatch,view_api,selected]
  induction source.api with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons,List.find?_cons]
    split
    · rw [List.find?_cons]
      split
      · rfl
      · exact ih
    · rename_i no
      have h : (a.subpath == subpath) = false := Bool.eq_false_iff.mpr no
      rw [h,Bool.false_and]
      exact ih

namespace Checked

variable (ok : Checked source subpath keep)

include ok

theorem retains (found : dispatch source subpath name = some x) : x ∈ keep := by
  unfold dispatch at found
  cases hit : source.api.find? (fun a => a.subpath == subpath && a.name == name) with
  | none => rw [hit] at found; cases found
  | some a =>
    rw [hit] at found
    have path := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.find?_some (p := fun a : API => a.subpath == subpath && a.name == name) hit)).1
    cases Option.some.inj found
    exact (ok.roots a (List.mem_of_find?_eq_some hit) path).1

theorem implementation_eq (path : r.subpath = subpath) :
    implementation (view source subpath keep) r = implementation source r := by
  unfold implementation
  rw [path,view_dispatch]
  cases found : dispatch source subpath r.name with
  | none => rfl
  | some x => exact lookup_kept (ok.retains found)

theorem ready_iff (path : r.subpath = subpath) :
    Ready (view source subpath keep) r ↔ Ready source r := by
  unfold Ready
  rw [ok.implementation_eq path]

theorem answers_iff (path : r.subpath = subpath) :
    Answers (view source subpath keep) r out tr ↔ Answers source r out tr := by
  unfold Answers
  rw [ok.implementation_eq path]
  have kept : ∀ g, implementation source r = some g →
      ∃ target, lookup (view source subpath keep).graph.program target = some g := by
    intro g found
    unfold implementation at found
    rw [path] at found
    cases hit : dispatch source subpath r.name with
    | none => rw [hit] at found; cases found
    | some target =>
      rw [hit] at found
      exact ⟨target,ok.lookup_iff.mpr ⟨ok.retains hit,found⟩⟩
  constructor
  · rintro ⟨g,found,admits,calls,post,ran⟩
    obtain ⟨_,hit⟩ := kept g found
    exact ⟨g,found,admits,(ok.respect_iff hit).mp calls,post,(ok.execution_iff hit).mp ran⟩
  · rintro ⟨g,found,admits,calls,post,ran⟩
    obtain ⟨_,hit⟩ := kept g found
    exact ⟨g,found,admits,(ok.respect_iff hit).mpr calls,post,(ok.execution_iff hit).mpr ran⟩

theorem session_iff {rs : List Request} {answers : List (Completion × History)}
    (paths : ∀ r ∈ rs, r.subpath = subpath) :
    Session (view source subpath keep) rs answers ↔ Session source rs answers := by
  constructor
  · intro history
    induction history with
    | done => exact .done
    | call ans _ ih =>
      exact .call ((ok.answers_iff (paths _ (.head _))).mp ans) (ih fun r m => paths r (.tail _ m))
  · intro history
    induction history with
    | done => exact .done
    | call ans _ ih =>
      exact .call ((ok.answers_iff (paths _ (.head _))).mpr ans) (ih fun r m => paths r (.tail _ m))

theorem valid (src : Package.Bound raw source) (verified : Package.Verified raw)
    (hit : lookup (view source subpath keep).graph.program x = some f) :
    Valid (view source subpath keep).graph.program f :=
  (ok.valid_iff hit).mpr
    (functions src verified f (List.mem_of_find?_eq_some (ok.lookup_iff.mp hit).2))

theorem contract_iff (mem : x ∈ keep) :
    ContractAt (view source subpath keep).graph.program x ↔ ContractAt source.graph.program x := by
  constructor
  · rintro ⟨g,hit,total,law⟩
    refine ⟨g,(ok.lookup_iff.mp hit).2,total,fun args typed => ?_⟩
    obtain ⟨admit,calls,c,log,post,ran,_,_⟩ := law args typed
    have exec := (ok.execution_iff hit).mp ran
    exact ⟨admit,(ok.respect_iff hit).mp calls,c,log,post,exec,
      fun _ _ other => deterministic other exec,fun _ => reproduce exec⟩
  · rintro ⟨g,hit,total,law⟩
    have kept := ok.lookup_iff.mpr ⟨mem,hit⟩
    refine ⟨g,kept,total,fun args typed => ?_⟩
    obtain ⟨admit,calls,c,log,post,ran,_,_⟩ := law args typed
    have exec := (ok.execution_iff kept).mpr ran
    exact ⟨admit,(ok.respect_iff kept).mpr calls,c,log,post,exec,
      fun _ _ other => deterministic other exec,fun _ => reproduce exec⟩

theorem public_contract (src : Package.Bound raw source) (verified : Package.Verified raw)
    (mem : a ∈ (view source subpath keep).api) :
    ContractAt (view source subpath keep).graph.program a.target := by
  obtain ⟨original,path⟩ := view_mem.mp mem
  exact (ok.contract_iff (ok.roots a original path).1).mpr (publicAPI src verified a original)

end Checked
end JsProof.PackagePrune
