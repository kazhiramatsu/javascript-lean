import PackageClient

/-!
Tree shaking for the closed, pure module grammar. The proposed list names
the functions to keep. It can include private functions unreachable from
the selected route. Every retained body must nonetheless be closed under
all syntactic calls, including skipped branches and argument expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

def retained (keep : List String) (name : String) : Bool :=
  keep.any fun id => decide (id = name)

theorem retained_iff {keep : List String} {name : String} :
    retained keep name = true ↔ name ∈ keep := by
  constructor
  · intro ok
    obtain ⟨id, mem, eq⟩ := Rows.witness ok
    exact (of_decide_eq_true eq : id = name) ▸ mem
  · intro mem
    induction mem with
    | head => rw [retained, List.any_cons, decide_eq_true rfl, Bool.true_or]
    | tail _ _ ih =>
      unfold retained at ih ⊢
      rw [List.any_cons, ih, Bool.or_true]

/-- Retain the actual declarations, including their original order, body,
parameters, positions, domain, precondition and postcondition. -/
def program (p : Program) (keep : List String) : Program :=
  p.filter fun f => retained keep f.name

mutual
  def closed (keep : List String) : Expr → Bool
    | .lit _ | .var .. => true
    | .neg a => closed keep a
    | .bin _ a b | .bind _ _ a b => closed keep a && closed keep b
    | .cond c a b => closed keep c && (closed keep a && closed keep b)
    | .call name _ args => retained keep name && closedArgs keep args

  def closedArgs (keep : List String) : List Expr → Bool
    | [] => true
    | a :: rest => closed keep a && closedArgs keep rest
end

/-- The named call occurs anywhere in the expression. This relation is
independent of evaluation order, actual inputs and the retention check. -/
inductive Invokes (name : String) : Expr → Prop where
  | direct : Invokes name (.call name pos args)
  | argument : a ∈ args → Invokes name a → Invokes name (.call x pos args)
  | neg : Invokes name a → Invokes name (.neg a)
  | left : Invokes name a → Invokes name (.bin op a b)
  | right : Invokes name b → Invokes name (.bin op a b)
  | test : Invokes name c → Invokes name (.cond c a b)
  | yes : Invokes name a → Invokes name (.cond c a b)
  | no : Invokes name b → Invokes name (.cond c a b)
  | init : Invokes name a → Invokes name (.bind x pos a b)
  | body : Invokes name b → Invokes name (.bind x pos a b)

variable {p : Program} {keep : List String} {x y : String} {f : Function}

private theorem argument {a : Expr} {args : List Expr} (mem : a ∈ args)
    (ok : closedArgs keep args = true) : closed keep a = true := by
  induction mem with
  | head => exact (Bool.and_eq_true_iff.mp ok).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem static {e : Expr} (ok : closed keep e = true) (site : Invokes x e) : x ∈ keep := by
  induction site with
  | direct => exact retained_iff.mp (Bool.and_eq_true_iff.mp ok).1
  | argument mem _ ih => exact ih (argument mem (Bool.and_eq_true_iff.mp ok).2)
  | neg _ ih => exact ih ok
  | left _ ih | test _ ih | init _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih | body _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | yes _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  | no _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

theorem lookup_kept (mem : x ∈ keep) : lookup (program p keep) x = lookup p x := by
  unfold lookup program
  induction p with
  | nil => rfl
  | cons f p ih =>
    rw [List.filter_cons, List.find?_cons]
    cases eq : f.name == x with
    | true =>
      have yes : retained keep f.name = true :=
        retained_iff.mpr ((of_decide_eq_true eq : f.name = x).symm ▸ mem)
      rw [ite_eq_left yes, List.find?_cons, eq]
    | false =>
      split
      · rw [List.find?_cons, eq]; exact ih
      · exact ih

theorem lookup_iff : lookup (program p keep) x = some f ↔ x ∈ keep ∧ lookup p x = some f := by
  constructor
  · intro hit
    have eq : f.name = x :=
      of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == x) hit)
    have kept : retained keep f.name = true :=
      (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).2
    have mem : x ∈ keep := retained_iff.mp (eq ▸ kept)
    exact ⟨mem,(lookup_kept mem).symm.trans hit⟩
  · rintro ⟨mem, hit⟩
    exact (lookup_kept mem).trans hit

def selected (source : Image) (subpath : String) : List API :=
  source.api.filter (fun a => decide (a.subpath = subpath))

/-- A program view of a single route. The source units remain provenance.
This is not a new parse of the package or a claim about unrelated routes. -/
def view (source : Image) (subpath : String) (keep : List String) : Image :=
  { source with
    routes := source.routes.filter (fun r => decide (r.1 = subpath))
    graph := {source.graph with
      program := program source.graph.program keep
      entryPoints := ((selected source subpath).map API.target).eraseDups} }

private def row (p : Program) (keep : List String) (name : String) : Bool :=
  match lookup p name with
  | none => false
  | some f => closed keep f.body

def check (source : Image) (subpath : String) (keep : List String) : Bool :=
  let p := source.graph.program
  let api := selected source subpath
  decide (keep.Nodup ∧ (p.map (·.name)).Nodup) &&
    keep.all (row p keep) && (!api.isEmpty && api.all fun a =>
      retained keep a.target && decide (dispatch source subpath a.name = some a.target))

structure Checked (source : Image) (subpath : String) (keep : List String) : Prop where
  distinct : keep.Nodup
  original : (source.graph.program.map (·.name)).Nodup
  declared : ∀ x ∈ keep, ∃ f, lookup source.graph.program x = some f ∧ closed keep f.body = true
  present : ∃ a ∈ source.api, a.subpath = subpath
  roots : ∀ a ∈ source.api, a.subpath = subpath →
    a.target ∈ keep ∧ dispatch source subpath a.name = some a.target

variable {source : Image} {subpath : String} {a : API}

theorem selected_iff : a ∈ selected source subpath ↔ a ∈ source.api ∧ a.subpath = subpath := by
  rw [selected, List.mem_filter, decide_eq_true_eq]

theorem checked (ok : check source subpath keep = true) : Checked source subpath keep := by
  obtain ⟨body, api⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨distinct, all⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨keys, originals⟩ := of_decide_eq_true distinct
  obtain ⟨present, every⟩ := Bool.and_eq_true_iff.mp api
  refine ⟨keys, originals, ?_, ?_, ?_⟩
  · intro x mem
    have good := Rows.every all x mem
    unfold row at good
    cases found : lookup source.graph.program x with
    | none => rw [found] at good; contradiction
    | some f => rw [found] at good; exact ⟨f,rfl,good⟩
  · cases list : selected source subpath with
    | nil => rw [list] at present; contradiction
    | cons a rest =>
      have mem : a ∈ selected source subpath := by rw [list]; exact .head _
      exact ⟨a,selected_iff.mp mem⟩
  · intro a mem path
    obtain ⟨kept, hit⟩ := Bool.and_eq_true_iff.mp (Rows.every every a (selected_iff.mpr ⟨mem,path⟩))
    exact ⟨retained_iff.mp kept,of_decide_eq_true hit⟩

theorem Checked.lookup_iff (_ok : Checked source subpath keep) :
    lookup (view source subpath keep).graph.program x = some f ↔
      x ∈ keep ∧ lookup source.graph.program x = some f :=
  PackagePrune.lookup_iff

theorem Checked.root (ok : Checked source subpath keep) (mem : a ∈ source.api)
    (path : a.subpath = subpath) :
    ∃ f, lookup source.graph.program a.target = some f ∧
      lookup (view source subpath keep).graph.program a.target = some f := by
  have kept := (ok.roots a mem path).1
  obtain ⟨f, hit, _⟩ := ok.declared _ kept
  exact ⟨f,hit,ok.lookup_iff.mpr ⟨kept,hit⟩⟩

theorem Checked.body (ok : Checked source subpath keep)
    (hit : lookup (view source subpath keep).graph.program x = some f) :
    closed keep f.body = true := by
  obtain ⟨mem, found⟩ := ok.lookup_iff.mp hit
  obtain ⟨_, eq, valid⟩ := ok.declared x mem
  cases Option.some.inj (found.symm.trans eq)
  exact valid

theorem Checked.callee (ok : Checked source subpath keep)
    (hit : lookup (view source subpath keep).graph.program x = some f) (site : Invokes y f.body) :
    ∃ g, lookup source.graph.program y = some g ∧
      lookup (view source subpath keep).graph.program y = some g := by
  have kept := static (ok.body hit) site
  obtain ⟨g, found, _⟩ := ok.declared _ kept
  exact ⟨g,found,ok.lookup_iff.mpr ⟨kept,found⟩⟩

end JsProof.PackagePrune
