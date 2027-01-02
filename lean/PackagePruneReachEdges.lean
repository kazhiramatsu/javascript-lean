import PackagePrune

/-!
Static edges used by the pruning worklist. They are exactly the syntactic
Invokes relation, including calls nested in argument expressions and all
branches of control flow. No evaluation of expressions is required.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

namespace Work

mutual
  def sites : Expr → List String
    | .lit _ | .var .. => []
    | .neg a => sites a
    | .bin _ a b | .bind _ _ a b => sites a ++ sites b
    | .cond c a b => sites c ++ (sites a ++ sites b)
    | .call x _ args => x :: argSites args

  def argSites : List Expr → List String
    | [] => []
    | a :: args => sites a ++ argSites args
end

variable {name : String} {p : Program} {e : Expr} {args : List Expr} {keep : List String}

mutual
  private theorem ofSites {e : Expr} (mem : name ∈ sites e) : Invokes name e := by
    cases e with
    | lit | var => contradiction
    | neg => exact .neg (ofSites mem)
    | bin =>
      rcases List.mem_append.mp mem with l | r
      · exact .left (ofSites l)
      · exact .right (ofSites r)
    | bind =>
      rcases List.mem_append.mp mem with l | r
      · exact .init (ofSites l)
      · exact .body (ofSites r)
    | cond =>
      rcases List.mem_append.mp mem with c | arms
      · exact .test (ofSites c)
      rcases List.mem_append.mp arms with a | b
      · exact .yes (ofSites a)
      · exact .no (ofSites b)
    | call =>
      rcases List.mem_cons.mp mem with eq | rest
      · cases eq; exact .direct
      obtain ⟨a,member,call⟩ := ofArgs rest
      exact .argument member call
  termination_by structural e

  private theorem ofArgs {args : List Expr} (mem : name ∈ argSites args) :
      ∃ a ∈ args, Invokes name a := by
    cases args with
    | nil => contradiction
    | cons a rest =>
      rcases List.mem_append.mp mem with first | later
      · exact ⟨a,.head _,ofSites first⟩
      obtain ⟨b,member,call⟩ := ofArgs later
      exact ⟨b,.tail _ member,call⟩
  termination_by structural args
end

private theorem inArgs (mem : e ∈ args) (site : name ∈ sites e) : name ∈ argSites args := by
  induction mem with
  | head => exact List.mem_append.mpr (.inl site)
  | tail _ _ ih => exact List.mem_append.mpr (.inr ih)

theorem sites_iff : name ∈ sites e ↔ Invokes name e := by
  refine ⟨ofSites,fun site => ?_⟩
  induction site with
  | direct => exact .head _
  | argument mem _ ih => exact .tail _ (inArgs mem ih)
  | neg _ ih => exact ih
  | left _ ih | test _ ih | init _ ih => exact List.mem_append.mpr (.inl ih)
  | right _ ih | body _ ih => exact List.mem_append.mpr (.inr ih)
  | yes _ ih => exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ih)))
  | no _ ih => exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr ih)))

def edges (p : Program) (x : String) : List String :=
  match lookup p x with
  | none => []
  | some f => sites f.body

theorem edges_iff {x : String} :
    name ∈ edges p x ↔ ∃ f, lookup p x = some f ∧ Invokes name f.body := by
  unfold edges
  cases lookup p x with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some f =>
    refine ⟨fun h => ⟨f,rfl,sites_iff.mp h⟩,?_⟩
    rintro ⟨_,eq,site⟩
    cases Option.some.inj eq
    exact sites_iff.mpr site

mutual
  theorem closed_of {e : Expr} (covered : ∀ x, Invokes x e → x ∈ keep) : closed keep e = true := by
    cases e with
    | lit | var => rfl
    | neg a => exact closed_of (e := a) (fun x h => covered x (.neg h))
    | bin =>
      exact Bool.and_eq_true_iff.mpr
        ⟨closed_of (fun x h => covered x (.left h)),closed_of (fun x h => covered x (.right h))⟩
    | bind =>
      exact Bool.and_eq_true_iff.mpr
        ⟨closed_of (fun x h => covered x (.init h)),closed_of (fun x h => covered x (.body h))⟩
    | cond =>
      exact Bool.and_eq_true_iff.mpr
        ⟨closed_of (fun x h => covered x (.test h)),Bool.and_eq_true_iff.mpr
          ⟨closed_of (fun x h => covered x (.yes h)),closed_of (fun x h => covered x (.no h))⟩⟩
    | call name _ _ =>
      exact Bool.and_eq_true_iff.mpr
        ⟨retained_iff.mpr (covered name .direct),
          closedArgs_of (fun _ mem x h => covered x (.argument mem h))⟩
  termination_by structural e

  theorem closedArgs_of {args : List Expr} (covered : ∀ a ∈ args, ∀ x, Invokes x a → x ∈ keep) :
      closedArgs keep args = true := by
    cases args with
    | nil => rfl
    | cons a rest =>
      exact Bool.and_eq_true_iff.mpr
        ⟨closed_of (covered a (.head _)),closedArgs_of (fun b m => covered b (.tail _ m))⟩
  termination_by structural args
end

end Work

theorem closed_iff {keep : List String} {e : Expr} :
    closed keep e = true ↔ ∀ x, Invokes x e → x ∈ keep :=
  ⟨fun h _ site => static h site,Work.closed_of⟩

private theorem all {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ a ∈ xs, f a = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.all_cons,h a (.head _),ih (fun b m => h b (.tail _ m))]
    rfl

theorem check_iff {source : Image} {subpath : String} {keep : List String} :
    check source subpath keep = true ↔ Checked source subpath keep := by
  refine ⟨checked,fun h => ?_⟩
  unfold check
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨h.distinct,h.original⟩,all ?_⟩,Bool.and_eq_true_iff.mpr ⟨?_,all ?_⟩⟩
  · intro x mem
    obtain ⟨f,hit,valid⟩ := h.declared x mem
    change (match lookup source.graph.program x with
      | none => false
      | some g => closed keep g.body) = true
    rw [hit]
    exact valid
  · obtain ⟨a,mem,path⟩ := h.present
    have row := selected_iff.mpr ⟨mem,path⟩
    cases items : selected source subpath with
    | nil => rw [items] at row; cases row
    | cons => rfl
  · intro a mem
    obtain ⟨orig,path⟩ := selected_iff.mp mem
    obtain ⟨kept,dispatch⟩ := h.roots a orig path
    exact Bool.and_eq_true_iff.mpr ⟨retained_iff.mpr kept,decide_eq_true dispatch⟩

end JsProof.PackagePrune
