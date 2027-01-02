import JSourceCallTreeParser

/-! Source spelling and syntax are recovered from every successful parse.
Conversely, every valid tree survives the front end without changes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

theorem complete :
    (∀ q, Valid q → parse (raw q) = some q) ∧
    (∀ args, AllValid args → parseArgs (spellings args) = some args) := by
  refine mutual_induction (fun _ => rfl) ?_ (fun _ => rfl) ?_
  · intro p args ih valid
    obtain ⟨name,count,good⟩ := valid
    simp only [raw,parse,(lengths .undef args).2.2,ite_eq_left count,ih good,
      (read_iff (p := p) (source := p.text)).mpr ⟨rfl,name⟩]
    rfl
  · intro q rest a b valid
    obtain ⟨first,tail⟩ := valid
    rw [spellings,parseArgs,a first,b tail]
    rfl

theorem parse_iff : parse text = some q ↔ text = raw q ∧ Valid q :=
  ⟨sound.1 text q,fun h => h.1.symm ▸ complete.1 _ h.2⟩

theorem args_iff : parseArgs sources = some args ↔ sources = spellings args ∧ AllValid args :=
  ⟨sound.2 sources args,fun h => h.1.symm ▸ complete.2 _ h.2⟩

theorem all_iff : AllValid args ↔ ∀ q ∈ args, Valid q := by
  induction args with
  | nil => exact ⟨fun _ _ mem => (by cases mem),fun _ => trivial⟩
  | cons q rest ih => rw [AllValid,ih,List.forall_mem_cons]

theorem binding (ok : parse text = some q) :
    text = raw q ∧ Valid q ∧
      (∀ p ∈ terms q, Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)]) ∧
      (terms q ≠ [] → Flow.Verified (Pipe.functions 0 (terms q)) (Pipe.contracts 0 (terms q))) :=
  ⟨(parse_iff.mp ok).1,(parse_iff.mp ok).2,fun p _ => p.moduleResult,Pipe.verified⟩

def compile (text : Text) := (parse text).map expression

theorem compile_iff :
    compile text = some e ↔ ∃ q, parse text = some q ∧ expression q = e :=
  Option.map_eq_some_iff

theorem read_none_iff (source : String) :
    read source = none ↔
      Param.accept source = none ∨ 9007199254740991 < (Nested.utf16 source).length := by
  have fit : Nested.fits [source] = true ↔ (Nested.utf16 source).length ≤ 9007199254740991 := by
    simp [Nested.fits]
  have absent : Pipe.read source = none ↔ Param.accept source = none := by
    unfold Pipe.read
    split
    · exact ⟨fun _ => by assumption,fun _ => rfl⟩
    · next eq => exact ⟨fun h => (by cases h),fun h => by cases eq.symm.trans h⟩
  rw [read]
  split
  · next good =>
    rw [absent]
    exact ⟨Or.inl,fun h => h.resolve_right (Nat.not_lt_of_ge (fit.mp good))⟩
  · next bad => exact ⟨fun _ => Or.inr (Nat.lt_of_not_ge (fun h => bad (fit.mpr h))),fun _ => rfl⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.complete
#print axioms JsProof.JSCert.Source.CallTree.parse_iff
#print axioms JsProof.JSCert.Source.CallTree.args_iff
#print axioms JsProof.JSCert.Source.CallTree.all_iff
#print axioms JsProof.JSCert.Source.CallTree.binding
#print axioms JsProof.JSCert.Source.CallTree.compile_iff
#print axioms JsProof.JSCert.Source.CallTree.read_none_iff
