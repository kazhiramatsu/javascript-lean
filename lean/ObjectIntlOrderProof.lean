import ObjectIntlOrderHooks

/-!
A success requires an untruncated log and completion. For the exception
path we exhibit the active getter, the successful prefix, and the actual
constructor inherited by the thrown object at the point of assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Order
open Values (Text)

structure Trial where
  members : List Property
  raises : Bool
  expected : List Text
  deriving Repr, Lean.ToExpr

def recognizes (ps : List Property) (h : Store) (i : ObjectId) :=
  match get (getters ps) h i (field "constructor") (.object i) 2 with
  | some (.normal (.object 2),_) => true
  | _ => false

def acceptsResult (t : Trial) : Completion Unit → Store → Bool
  | .normal _,h => !t.raises && decide (h.extra.events = t.expected)
  | .throwValue (.object i),h =>
    t.raises && recognizes t.members h i && decide (h.extra.events = t.expected)
  | _,_ => false

def applicable : Service → Bool
  | .list | .relative | .segmenter => true
  | _ => false

def check (s : Service) (id : SymbolId) (t : Trial) : Bool :=
  applicable s && unique t.members &&
    (run s (hooks id t.members) (names s) (initial t.members)).any fun out =>
      acceptsResult t out.1 out.2

inductive Answer (s : Service) (id : SymbolId) (t : Trial) : Prop where
  | completed : t.raises = false → h.extra.events = t.expected →
      Trace s (hooks id t.members) (names s) (initial t.members) (.normal (),h) →
      (∀ k ∈ names s, ∃ u v w z,
        Get (getters t.members) u 1 (field k) (.object 1) 2 (.normal v,w) ∧
        Converted s (hooks id t.members).ops w k v z) →
      Answer s id t
  | raised : t.raises = true → h.extra.events = t.expected →
      Trace s (hooks id t.members) (names s) (initial t.members) (.throwValue (.object i),h) →
      names s = before ++ k::rest →
      Trace s (hooks id t.members) before (initial t.members) (.normal (),u) →
      Get (getters t.members) u 1 (field k) (.object 1) 2 (.throwValue (.object i),h) →
      Get (getters t.members) h i (field "constructor") (.object i) 2 (.normal (.object 2),q) →
      Answer s id t

variable {s : Service} {id : SymbolId} {t : Trial}

theorem recognized {ps h i} (yes : recognizes ps h i = true) :
    ∃ q, Get (getters ps) h i (field "constructor") (.object i) 2 (.normal (.object 2),q) := by
  rw [recognizes] at yes
  split at yes
  next q step => exact ⟨q,get_iff.mpr step⟩
  next => cases yes

theorem checked (ok : check s id t = true) : Answer s id t := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨_,result⟩ := ok
  cases eq : run s (hooks id t.members) (names s) (initial t.members) with
  | none => rw [eq] at result; cases result
  | some out =>
    obtain ⟨answer,h⟩ := out
    rw [eq] at result
    change acceptsResult t answer h = true at result
    have tr := traced eq
    cases answer with
    | typeError => cases result
    | normal ans =>
      rw [acceptsResult,Bool.and_eq_true,Bool.not_eq_true'] at result
      refine .completed result.1 (of_decide_eq_true result.2) tr ?_
      intro k mem
      obtain ⟨u,v,w,z,g,c⟩ := tr.covered k mem
      exact ⟨u,v,w,z,ordinary g,c⟩
    | throwValue e =>
      cases e with
      | symbol | primitive => cases result
      | object i =>
        rw [acceptsResult,Bool.and_eq_true,Bool.and_eq_true] at result
        obtain ⟨before,k,rest,u,path,prior,failed⟩ := tr.aborted
        obtain ⟨_,seen⟩ := recognized result.1.2
        exact .raised result.1.1 (of_decide_eq_true result.2) tr path prior
          (ordinary failed) seen

end JsProof.Objects.Intl.Options.Order
