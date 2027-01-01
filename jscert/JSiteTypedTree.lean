import JSiteTypedDeclarations

/-!
Associate the structural variable-collector witness with each AST sort.
This proof is needed because membership, unboxing and pair projection
can extract an AST from lists of arbitrarily high rank.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 4300000
set_option Elab.async false
set_option backward.match.sparseCases false

variable {a t : Ty} {ts : List Ty} {x y : T} {xs : List T} {k : String}

theorem treeTracked (h : treeSort a = true) : tracked a = true := by
  induction a <;> first | exact rfl | contradiction | skip
  case seq _ ih => exact ih h
  case opt _ ih => exact ih h
  case pair left right first _ =>
    change (tracked left || tracked right) = true
    rw [first (Bool.and_eq_true_iff.mp h).1]
    rfl

theorem scanBranch (sort : branchSort a = true) (h : Scanned x) : Stable a x := by
  cases a <;> first | contradiction | exact fun _ => h

theorem scanTree (sort : treeSort a = true) (h : Stable a x) (ok : x.ok = true) :
    Scanned x := by
  induction a generalizing x <;> first | contradiction | exact h ok | skip
  case t_string => exact (h ok).scanned
  case t_number =>
    obtain ⟨n,rfl⟩ := h ok
    exact .value _
  case t_propname => exact (h ok).1
  case t_literal =>
    rcases h ok with rfl|⟨k,d,rfl,ordinary⟩
    · exact .atom _
    · exact Scanned.single ordinary (.value _)
  case t_funcbody =>
    cases h ok
    exact .stop _ _
  case seq child ih =>
    have member : treeSort child = true := sort
    obtain ⟨ys,rfl⟩ := h.1 (treeTracked member) ok
    exact .list fun y mem => ih member (h.2 y mem) (children (goodArgs ok) mem)
  case opt child ih =>
    have member : treeSort child = true := sort
    rcases h.1 (treeTracked member) ok with rfl|⟨y,rfl⟩
    · exact .atom _
    · exact Scanned.single rfl
        (ih member (h.2 y (List.mem_singleton_self y)) (Site.first (goodArgs ok)))
  case pair left right fst snd =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp sort
    have both : (tracked left || tracked right) = true := by
      rw [treeTracked a]
      rfl
    obtain ⟨v,w,rfl⟩ := h.1 both ok
    have parts := h.2 v w rfl
    exact .paired (fst a parts.1 (Site.first (goodArgs ok)))
      (snd b parts.2 (Site.first (Site.rest (goodArgs ok))))

theorem Many.scanned (items : Many ts xs) (sorts : ts.all treeSort = true)
    (ok : xs.all T.ok = true) : Labels xs := by
  induction items with
  | nil => exact .empty
  | cons h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp sorts
    exact Labels.add (scanTree head h (Site.first ok)) (ih tail (Site.rest ok))

theorem branch (r : route k ts.length = some (k,ts.length,"node")) (ordinary : Plain k = true)
    (output : branchSort t = true) (sorts : ts.all treeSort = true) :
    Produces k ts t := by
  intro xs args
  rw [←args.width] at r
  cases ok : xs.all T.ok with
  | false => simpa [op,ok] using fault t k
  | true => exact stored r (scanBranch output (.plain ordinary (args.scanned sorts ok)))

theorem bindings (pairs : Stable (.seq (.pair .t_string (.opt .t_expr))) x) (ok : x.ok = true) :
    Rows x := by
  obtain ⟨ys,rfl⟩ := pairs.1 rfl ok
  refine ⟨ys,rfl,?_⟩
  intro y member
  have row := pairs.2 y member
  have clean := children (goodArgs ok) member
  obtain ⟨v,w,rfl⟩ := row.1 rfl clean
  obtain ⟨u,rfl⟩ := (row.2 _ _ rfl).1 (Site.first (goodArgs clean))
  exact ⟨u,w,rfl⟩

end JsProof.JSCert.Typed.Stored
