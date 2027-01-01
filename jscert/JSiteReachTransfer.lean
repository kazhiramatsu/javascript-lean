import JSiteReachApply

/-!
A transfer at a fixed root. Only the smaller representation checks on
the actual judgments are assumed at the start. Before asking for any
child's store postcondition, establish the store precondition of that
child, including saved states in its control term.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Site Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Entry (base : Watch) : Judgment → Prop
  | .javascript _ _ => base.root = initial
  | .prog s _ p _ => Retains base s.val ∧ Admitted base s.val p.val
  | .stat s _ p _ => Retains base s.val ∧ Admitted base s.val p.val
  | .expr s _ p _ => Retains base s.val ∧ Admitted base s.val p.val
  | .spec s _ p _ => Retains base s.val ∧ Admitted base s.val p.val

def Return (base : Watch) : Judgment → Prop
  | .javascript _ o | .prog _ _ _ o | .stat _ _ _ o | .expr _ _ _ o => Outcome base o.val
  | .spec _ _ _ r => Reply base r.val

def Entries (base : Watch) (xs : List Judgment) := ∀ x ∈ xs, Entry base x

def Post (base : Watch) (g : Judgment) :=
  Inputs g ∧ Output g ∧ (Entry base g → Return base g)

def Prior (base : Watch) (xs : List Judgment) := ∀ x ∈ xs, Post base x

def Transfer (base : Watch) (g : Judgment) (xs : List Judgment) :=
  Inputs g → Output g → Entry base g → Prior base xs → Return base g ∧ Entries base xs

variable {base : Watch} {a b : Judgment} {xs : List Judgment}

theorem noMore : Entries base [] := by intro _ mem; cases mem

theorem oneMore (h : Entry base a) : Entries base [a] := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact h

theorem twoMore (h : Entry base a) (k : Entry base b) : Entries base [a,b] := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact oneMore k _ tail

theorem firstChild (h : Prior base (a::xs)) : Post base a := h _ (.head _)

theorem later (h : Prior base (a::b::xs)) : Post base b := h _ (.tail _ (.head _))

theorem neutral {k : String} {xs : List T}
    (rt : route k xs.length = some (k,xs.length,"node")) (idx : Index k none []) :
    Control base (op {} k xs) := by
  by_cases ready : xs.all T.ok = true
  · rw [Invariant.node_eq rt ready]
    exact clear idx
  · have bad : op {} k xs = .fault k := by simp [op,ready]
    rw [bad]
    exact clear (by change Index "" none []; decide +kernel)

theorem admittedDelete {s : State} {l : E .t_env_loc} (k : E .t_string)
    {e : E .t_env_record} (read : holds (F.env_record_binds_3 s l e))
    (ok : (F.spec_env_record_delete_binding_1_3 l k e).val.ok = true) :
    Admitted base s.val (F.spec_env_record_delete_binding_1_3 l k e).val := by
  have ready := Site.inputs deletion [l.val,k.val,e.val] ok
  change Admitted base s.val (op {} deletion [l.val,k.val,e.val])
  rw [Invariant.node_eq r702 ready]
  exact .inr ⟨rfl,envKnown read,envRead read⟩

theorem deleteBound (s : State) (l : E .t_env_loc) (k : E .t_string) (d : E .t_decl_env_record)
    (ok : (F.spec_env_record_delete_binding_1_3 l k (F.env_record_decl_1 d)).val.ok = true)
    (keep : Retains base s.val)
    (ctrl : Admitted base s.val (F.spec_env_record_delete_binding_1_3 l k (F.env_record_decl_1 d)).val) :
    Bound (s.val.atN 1) l.val ∧ (getKey (s.val.atN 1) l.val).tag = "env_record_decl" := by
  let e := F.env_record_decl_1 d
  have ready := Site.inputs deletion [l.val,k.val,e.val] ok
  change Admitted base s.val (op {} deletion [l.val,k.val,e.val]) at ctrl
  rw [Invariant.node_eq r702 ready] at ctrl
  have good : l.val.ok = true := Site.first ready
  have nonempty : l.val ≠ .fault "index" := by
    intro bad
    rw [bad] at good
    simp [T.ok] at good
  have kept := ctrl.bound keep rfl nonempty
  refine ⟨kept.1,kept.2 ?_⟩
  change (F.env_record_decl_1 d).val.tag = _
  rw [isDeclaration (Site.first (Site.rest (Site.rest ready)))]
  rfl

theorem chooseControl {t : Ty} (p : Prop) (x y : E t)
    (a : Control base x.val) (b : Control base y.val) :
    Control base (choose p x y).val := by
  unfold choose
  split <;> assumption

theorem equalControl {t : Ty} {x y : E t} (eq : x = y) (h : Control base y.val) :
    Control base x.val := by rw [eq]; exact h

end JsProof.JSCert.Typed.Reach
