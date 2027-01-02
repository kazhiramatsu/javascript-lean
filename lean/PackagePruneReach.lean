import PackagePruneReachWork

/-!
The least static function selection for one public route. Reachability is
inductive over the original qualified lookups. A missing root or callee
is left in the result so that the independent pruning check rejects it.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

inductive Reached (source : Image) (subpath : String) : String → Prop where
  | root {a : API} : a ∈ source.api → a.subpath = subpath → Reached source subpath a.target
  | call {x y : String} {f : Function} :
      Reached source subpath x → lookup source.graph.program x = some f →
      Invokes y f.body → Reached source subpath y

private def seeds (source : Image) (subpath : String) : List String :=
  Work.merge ((selected source subpath).map API.target) []

def reachable (source : Image) (subpath : String) : List String :=
  let p := source.graph.program
  Work.grow p p.length (p.map (·.name)) (seeds source subpath)

variable {source : Image} {subpath : String} {keep : List String} {x : String}

private theorem finished :
    Work.Finished source.graph.program (source.graph.program.map (·.name))
      (seeds source subpath) (reachable source subpath) :=
  Work.finished (by rw [List.length_map]; exact Nat.le_refl _) (Work.merge_distinct .nil)

theorem reachable_distinct : (reachable source subpath).Nodup := finished.distinct

theorem reachable_iff : x ∈ reachable source subpath ↔ Reached source subpath x := by
  constructor
  · refine Work.invariant (P := Reached source subpath) ?_ ?_ x
    · intro name mem
      rcases Work.merge_iff.mp mem with root | empty
      · obtain ⟨a,member,rfl⟩ := Rows.mapped root
        obtain ⟨orig,path⟩ := selected_iff.mp member
        exact .root orig path
      · cases empty
    · intro name seen next mem
      obtain ⟨f,hit,site⟩ := Work.edges_iff.mp mem
      exact .call seen hit site
  · intro path
    induction path with
    | root member eq =>
      exact finished.includes _ (Work.merge_iff.mpr
        (.inl (Rows.mapMem API.target (selected_iff.mpr ⟨member,eq⟩))))
    | @call name next f _ hit site ih =>
      have eq : f.name = name :=
        of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == name) hit)
      have mem := Rows.mapMem (fun a : Function => a.name) (List.mem_of_find?_eq_some hit)
      exact finished.expanded name (eq ▸ mem) ih next (Work.edges_iff.mpr ⟨f,hit,site⟩)

/-- Any successful proposal may keep extra functions but cannot omit a
statically reachable function, even in a never-evaluated branch. -/
theorem minimal (ok : check source subpath keep = true) :
    ∀ x ∈ reachable source subpath, x ∈ keep := by
  have policy := checked ok
  intro name mem
  have path := reachable_iff.mp mem
  clear mem
  induction path with
  | root member path => exact (policy.roots _ member path).1
  | call _ hit site ih => exact static (policy.body (policy.lookup_iff.mpr ⟨ih,hit⟩)) site

/-- The conditions needed on a raw Image. No resolution requirements
are imposed on calls made only by declarations outside the selection. -/
structure Available (source : Image) (subpath : String) : Prop where
  unique : (source.graph.program.map (·.name)).Nodup
  present : ∃ a ∈ source.api, a.subpath = subpath
  names : ∀ a ∈ source.api, a.subpath = subpath → dispatch source subpath a.name = some a.target
  resolved : ∀ x, Reached source subpath x → ∃ f, lookup source.graph.program x = some f

theorem available (ok : check source subpath keep = true) : Available source subpath := by
  have policy := checked ok
  refine ⟨policy.original,policy.present,fun a m e => (policy.roots a m e).2,?_⟩
  intro name path
  obtain ⟨f,hit,_⟩ := policy.declared name (minimal ok name (reachable_iff.mpr path))
  exact ⟨f,hit⟩

theorem Available.accept (h : Available source subpath) :
    check source subpath (reachable source subpath) = true := by
  refine check_iff.mpr ⟨reachable_distinct,h.unique,?_,h.present,?_⟩
  · intro name mem
    have path := reachable_iff.mp mem
    obtain ⟨f,hit⟩ := h.resolved name path
    exact ⟨f,hit,closed_iff.mpr (fun _ site => reachable_iff.mpr (.call path hit site))⟩
  · intro a mem path
    exact ⟨reachable_iff.mpr (.root mem path),h.names a mem path⟩

theorem reachable_checked (ok : check source subpath keep = true) :
    check source subpath (reachable source subpath) = true :=
  (available ok).accept

theorem reachable_check_iff :
    check source subpath (reachable source subpath) = true ↔
    ∃ keep, check source subpath keep = true :=
  ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => reachable_checked h⟩

theorem route {raw file : String} (src : Package.Bound raw source) (exactNames : Exact source)
    (distinct : (source.graph.program.map (·.name)).Nodup)
    (resolved : ∀ f ∈ source.graph.program, ∀ y, Invokes y f.body →
      ∃ g, lookup source.graph.program y = some g)
    (present : (subpath,file) ∈ source.routes) :
    check source subpath (reachable source subpath) = true := by
  obtain ⟨a,mem,path,_⟩ := entry src _ present
  refine Available.accept ⟨distinct,⟨a,mem,path⟩,?_,?_⟩
  · intro b m eq
    rw [← eq]
    exact publicName exactNames b m
  · intro name seen
    cases seen with
    | @root b member _ =>
      have root : b.target ∈ source.graph.entryPoints := by
        rw [src.publicNames]
        exact Rows.dedup.mpr (Rows.mapMem API.target member)
      have input := Rows.every src.inputs b.target root
      unfold Linked.unrestricted at input
      cases hit : lookup source.graph.program b.target with
      | none => rw [hit] at input; contradiction
      | some g => exact ⟨g,rfl⟩
    | call _ hit site => exact resolved _ (List.mem_of_find?_eq_some hit) name site

end JsProof.PackagePrune
