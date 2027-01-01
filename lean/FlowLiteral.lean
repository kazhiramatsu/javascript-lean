import FlowDefineRules
import FlowFrames
import FlowClosure

/-!
Fresh object literals with ordinary key/value fields. The expression for a
field may itself depend on the new world. This rule applies when evaluating
that expression leaves the world unchanged, which includes local references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor Search)
variable {m : Module} {sys : Machine} {s t u z : World} {i : Nat} {v : Val}
  {k : Key} {o : Object} {a b : Expr} {fs : List (Option Expr × Expr)}

def blank : Object := {prototype := some 0}
def extend (s : World) (o : Object) : World := {s with heap := (s.heap.allocate o).2}

theorem extend_last (h : Heap) (a b : Object) :
    (h.allocate a).2.setNode h.nodes.length b = (h.allocate b).2 := by
  have last (ns : List Object) : (ns ++ [a]).set ns.length b = ns ++ [b] := by
    induction ns with
    | nil => rfl
    | cons x xs ih =>
      change x :: (xs ++ [a]).set xs.length b = x :: (xs ++ [b])
      rw [ih]
  dsimp only [Objects.Heap.allocate,Objects.Heap.setNode]
  rw [last]

theorem Runs.literal (fields : Runs sys (members m s.heap.nodes.length fs)
    (extend s blank) (.ok ()) t) :
    Runs sys (eval m (.record fs)) s (.ok (.object s.heap.nodes.length)) t := by
  apply Runs.value
  rw [evaluate]
  have fresh : Runs sys Act.allocate s (.ok s.heap.nodes.length) (extend s blank) :=
    .read (.write .done)
  exact fresh.thenDo (fields.thenDo .done)

/-- A computed anonymous class needs a second evaluation context
containing its inferred name. This literal rule works on the other forms. -/
def needsClassName : Expr → Bool
  | .classDef none _ _ _ none => true
  | _ => false

theorem Runs.fieldValue_unchanged (home : Nat) (k : Key)
    (value : Runs sys (eval m a) s (.ok v) s) (plain : needsClassName a = false) :
    Runs sys (fieldExpr m home k (eval m a) a) s (.ok v) s := by
  cases a with
  | arrow params body name =>
    have eq := (value.deterministic (Runs.arrow m params body name)).2
    have impossible := Closure.fresh s params body name
    rw [← eq] at impossible
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) impossible)
  | function binding params body name =>
    have eq := (value.deterministic (Runs.function m binding params body name)).2
    have impossible := Closure.ordinary_fresh s binding params body name
    rw [← eq] at impossible
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) impossible)
  | classDef name _ _ _ hint =>
    cases name <;> cases hint <;> first | exact value | cases plain
  | method => rw [eval,evaluate] at value; cases value
  | _ => exact value

theorem Runs.installField_of_eval (value : Runs sys (eval m a) s (.ok v) t)
    (data : Runs sys (Act.defineField i k v) t (.ok ()) u) :
    Runs sys (installField i k a v) t (.ok ()) u := by
  cases a with
  | method => rw [eval,evaluate] at value; cases value
  | _ => exact data

theorem Runs.field (k : Key) (plain : needsClassName a = false)
    (value : Runs sys (eval m a) (extend s o) (.ok v) (extend s o))
    (rest : Runs sys (members m s.heap.nodes.length fs)
      (extend s (o.put k (.fresh v))) (.ok ()) t) :
    Runs sys (members m s.heap.nodes.length ((some (.lit (keyValue k)),a)::fs))
      (extend s o) (.ok ()) t := by
  have write : Runs sys (Act.defineField s.heap.nodes.length k v)
      (extend s o) (.ok ()) (extend s (o.put k (.fresh v))) := by
    have hit : (extend s o).heap.node s.heap.nodes.length = some o := s.heap.node_allocate o
    rw [Act.defineField,Runs.read_iff,hit]
    simp only [extend,extend_last]
    exact .write .done
  have raw : Runs sys (eval m (.lit (keyValue k))) (extend s o) (.ok (keyValue k)) (extend s o) := .done
  rw [members]
  apply raw.thenDo
  rw [Act.toKey,staticKey]
  exact (value.fieldValue_unchanged _ k plain).thenDo ((value.installField_of_eval write).thenDo rest)

theorem Runs.assignMemberError {err : Abrupt}
    (base : Runs sys (eval m a) s (.ok (.object i)) u)
    (rhs : Runs sys (eval m b) u (.ok v) z)
    (write : Runs sys (Act.writeAt m i k v) z (.error err) t) :
    Runs sys (eval m (.assign (.get a k) b)) s (.error err) t := by
  have failure : Runs sys (evaluate m (.assign (.get a k) b)) s (.error err) t := by
    rw [evaluate]
    apply (base.memberRef k).thenDo
    rw [JsProof.Flow.rvalue,Act.bind]
    refine Runs.bind (a := .error err) (u := t) ?_ .done
    rw [assignment]
    exact rhs.thenDo write.writeReference
  rw [eval,force,Act.bind]
  exact failure.bind .done

theorem Extension.root (before : Extension m s.heap) :
    s.heap.node 0 = some {} := by
  obtain ⟨extra,eq⟩ := before.registry
  rw [Objects.Heap.node,eq]
  rfl

theorem Extension.field_absent (before : Extension m s.heap) (parent : o.prototype = some 0)
    (own : o.own k = none) :
    Search (extend s o).heap s.heap.nodes.length k (extend s o).heap.nodes.length none := by
  have root := Objects.Heap.allocate_preserves (before.root (s := s)) o
  have node : (extend s o).heap.node s.heap.nodes.length = some o := s.heap.node_allocate o
  have size : (extend s o).heap.nodes.length = s.heap.nodes.length + 1 :=
    List.length_append
  rw [size]
  apply Search.parent node own parent
  cases len : s.heap.nodes.length with
  | zero =>
    have gt := Objects.Heap.node_lt (before.root (s := s))
    rw [len] at gt
    exact False.elim (Nat.not_lt_zero _ gt)
  | succ _ => exact .missing root rfl rfl

end JsProof.Flow
