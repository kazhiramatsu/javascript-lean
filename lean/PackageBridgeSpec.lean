import PackageClient
import PackageRename

/-!
The emitted module has its own code. Contracts come from the source graph,
using the qualified name on the right of each renaming pair. The second
check below links those contracts to the actual post-link lookups, without
assuming how assembly transforms a declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Package.Bridge

open PackageRename (Table)

def attach (source : Image) (file : String) (names : Table) (d : Decl) : Result Function := do
  let target := Linked.qualify file d.name
  let some (id, _) := names.find? (fun row => row.2 == target)
    | reject "unmapped-declaration" target d.offset
  let some f := lookup source.graph.program id
    | reject "missing-function" id d.offset
  return ⟨d, f.domain, f.pre, f.post⟩

private def sameKinds : List Kind → List Kind → Bool
  | [], [] => true
  | .bigint :: xs, .bigint :: ys | .boolean :: xs, .boolean :: ys => sameKinds xs ys
  | _, _ => false

private theorem kinds_eq {xs ys : List Kind} (h : sameKinds xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> contradiction
    | cons y ys =>
      cases x <;> cases y <;> try contradiction
      all_goals exact congrArg _ (ih h)

private def sameFormula : Formula → Formula → Bool
  | .lit a, .lit b => decide (a = b)
  | .arg i, .arg j => decide (i = j)
  | .ne a b, .ne x y | .truncDiv a b, .truncDiv x y
  | .add a b, .add x y | .sub a b, .sub x y | .mul a b, .mul x y =>
      sameFormula a x && sameFormula b y
  | .ite a b c, .ite x y z => sameFormula a x && sameFormula b y && sameFormula c z
  | _, _ => false

private theorem formula_eq {x y : Formula} (h : sameFormula x y = true) : x = y := by
  induction x generalizing y with
  | lit | arg =>
    cases y <;> try contradiction
    exact congrArg _ (of_decide_eq_true h)
  | ne a b ih jh | truncDiv a b ih jh | add a b ih jh | sub a b ih jh | mul a b ih jh =>
    cases y <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    rw [ih l, jh r]
  | ite a b c ih jh kh =>
    cases y <;> try contradiction
    obtain ⟨ab,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp ab
    rw [ih l, jh m, kh r]

private def samePost : Post → Post → Bool
  | .ret x, .ret y => sameFormula x y
  | .rangeError, .rangeError => true
  | _, _ => false

private theorem post_eq {a b : Post} (h : samePost a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction | exact congrArg Post.ret (formula_eq h)

structure SameSpec (f g : Function) : Prop where
  domain : f.domain = g.domain
  pre : f.pre = g.pre
  post : f.post = g.post

def sameSpec (f g : Function) : Bool :=
  sameKinds f.domain g.domain && sameFormula f.pre g.pre && samePost f.post g.post

private theorem spec_eq {f g : Function} (h : sameSpec f g = true) : SameSpec f g := by
  obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨kinds_eq a, formula_eq b, post_eq c⟩

def contracts (names : Table) (p q : Program) : Bool :=
  p.all fun f => match (names.lookup f.name).bind (lookup q) with
    | none => false
    | some g => sameSpec f g

variable {names : Table} {p q : Program} {x y : String} {f g : Function}

theorem transferred (ok : contracts names p q = true) (row : names.lookup x = some y)
    (left : lookup p x = some f) (right : lookup q y = some g) : SameSpec f g := by
  have eq : f.name = x :=
    of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == x) left)
  have test := Rows.every ok f (List.mem_of_find?_eq_some left)
  rw [eq, row, Option.bind_some, right] at test
  exact spec_eq test

theorem SameSpec.typed (spec : SameSpec f g) (args : Args) : Typed f args ↔ Typed g args := by
  unfold Typed
  rw [spec.domain]

theorem SameSpec.admits (spec : SameSpec f g) (args : Args) : Admits f args ↔ Admits g args := by
  unfold Admits condition
  rw [spec.typed, spec.pre]

theorem SameSpec.expected (spec : SameSpec f g) (args : Args) :
    JsProof.expected f args = JsProof.expected g args := by
  unfold JsProof.expected
  rw [spec.post]

end JsProof.Package.Bridge
