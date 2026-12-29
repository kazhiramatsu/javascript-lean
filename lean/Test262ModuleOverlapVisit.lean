import Test262ModuleOverlapGraph

/-!
Async evaluation order persists across separate calls to Evaluate.
The initial launch list belongs to one synchronous turn only. When an
independent component completes, remove its own active rank and
preserve the relative order of every still-pending module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.ModuleOverlap
open ModuleTraversal

def next (q : Plan) : Plan := {q with initial := []}

def retire (q : Plan) (x : String) : Plan :=
  {next q with order := q.order.filter (fun y => decide (y ≠ x))}

theorem prior_order (q x) : (retire q x).order.Sublist q.order :=
  List.filter_sublist

theorem still_active (q : Plan) {x y} :
    y ∈ (retire q x).order ↔ y ∈ q.order ∧ y ≠ x := by
  rw [retire,List.mem_filter,decide_eq_true_eq]

theorem independent_completion (q : Plan) {a b c} (was : q.order = [a,b,c])
    (other : a ≠ c) (live : b ≠ c) :
    (retire q c).order = [a,b] := by
  simp only [retire,was,List.filter_cons,other,live,decide_true,ite_true,ne_eq,
    not_true_eq_false,not_false_eq_true,decide_false,Bool.false_eq_true,ite_false,List.filter_nil]

structure Stages where
  entry : Plan
  left : Plan
  middle : Plan
  right : Plan
  deriving Repr

def visitRoot (p : Program) (q : Plan) (root : String) :=
  visit p.code (visitBudget p.code) q [.visit root]

def build (p : Program) : Option Stages := do
  let entry ← visitRoot p {} p.name
  let left ← visitRoot p (next entry) p.root.left
  let middle ← visitRoot p (next left) p.root.middle
  let right ← visitRoot p (retire middle p.root.middle) p.root.right
  return ⟨entry,left,middle,right⟩

structure Traversals (p : Program) (s : Stages) : Prop where
  entry : Visits p.code {} [.visit p.name] s.entry
  began : Visits p.code (next s.entry) [.visit p.root.left] s.left
  intervening : Visits p.code (next s.left) [.visit p.root.middle] s.middle
  attached : Visits p.code (retire s.middle p.root.middle) [.visit p.root.right] s.right

theorem built {p s} (h : build p = some s) : Traversals p s := by
  obtain ⟨e,entry,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨a,first,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨c,other,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨d,last,h⟩ := Objects.Assign.bind_some_iff.mp h
  cases h
  exact ⟨visited entry,visited first,visited other,visited last⟩

theorem Traversals.unique {p s t} (a : Traversals p s) (b : Traversals p t) : s = t := by
  obtain ⟨e,l,c,r⟩ := s
  obtain ⟨e',l',c',r'⟩ := t
  have x : e = e' := a.entry.unique b.entry
  subst e'
  have x : l = l' := a.began.unique b.began
  subst l'
  have x : c = c' := a.intervening.unique b.intervening
  subst c'
  have x : r = r' := a.attached.unique b.attached
  subst r'
  rfl

def entered (p : Program) (l : Layout) (s : Stages) : Bool :=
  (s.entry.stack.isEmpty && s.left.stack.isEmpty && s.middle.stack.isEmpty) &&
  s.right.closed p.code &&
  decide (s.entry.initial = [p.root.provider,p.name]) &&
  decide (s.left.initial = [l.gate]) &&
  decide (s.middle.initial = [p.root.middle]) &&
  decide (s.right.initial = [l.signal]) &&
  decide (s.entry.order = [] ∧ s.entry.edges = []) &&
  decide (s.left.order = [l.gate,p.root.left]) &&
  decide (s.left.edges = [(l.gate,p.root.left)]) &&
  decide (s.middle.order = s.left.order ++ [p.root.middle]) &&
  decide (s.middle.edges = s.left.edges) &&
  decide ((retire s.middle p.root.middle).order = s.left.order) &&
  decide (s.right.order = s.left.order ++ [p.root.right]) &&
  decide (s.right.edges = s.left.edges ++ [(l.gate,p.root.right)])

structure Progress (p : Program) (l : Layout) (s : Stages) : Prop where
  steps : Traversals p s
  closed : s.entry.stack = [] ∧ s.left.stack = [] ∧ s.middle.stack = []
  allVisited : s.right.closed p.code = true
  setup : s.entry.initial = [p.root.provider,p.name]
  gate : s.left.initial = [l.gate]
  pause : s.middle.initial = [p.root.middle]
  signal : s.right.initial = [l.signal]
  start : s.entry.order = [] ∧ s.entry.edges = []
  ranks : s.left.order = [l.gate,p.root.left]
  waiting : s.left.edges = [(l.gate,p.root.left)]
  ongoing : s.middle.order = s.left.order ++ [p.root.middle]
  holds : s.middle.edges = s.left.edges
  preserved : (retire s.middle p.root.middle).order = s.left.order
  later : s.right.order = s.left.order ++ [p.root.right]
  both : s.right.edges = s.left.edges ++ [(l.gate,p.root.right)]

theorem progressed {p l s} (steps : Traversals p s) (h : entered p l s = true) :
    Progress p l s := by
  simp only [entered,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,m⟩,n⟩,o⟩,r⟩ := h
  exact ⟨steps,⟨a.1.1,a.1.2,a.2⟩,b,c,d,e,f,g,i,j,k,m,n,o,r⟩

theorem Progress.rank {p l s} (h : Progress p l s) :
    s.right.order = [l.gate,p.root.left,p.root.right] := by
  rw [h.later,h.ranks]; rfl

end JsProof.Test262.ModuleOverlap
