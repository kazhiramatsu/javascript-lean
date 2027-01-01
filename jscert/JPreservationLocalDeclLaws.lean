import JPreservationLocalDeclList

/-!
The empty statement completion must not erase the initialized cell.
In particular, a repeated declarator without an initializer cannot
restore undefined over the value just assigned by an earlier one.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

open Switch (Exact direct)
variable {name : E .t_string} {before next : St}

def initializedList (k x : T) := ls [initialized k x]
def repeatedList (k x : T) := ls [initialized k x,bare k]

theorem single_decl {head : Item} (a : Declaration cfg st cx head post name) :
    Declarations cfg st cx (F.sym47 head F.nil_0) post :=
  .cons a (.empty a.final (a.context.later a.frame))

theorem Resolution.declares (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x next v)
    (cell : Cell next.val l d k free old) :
    Effect cfg st.val cx.val (.node "stat_var_decl" [initializedList k x])
      (cell.after rhs.result).val (result "normal" emptyRV) := by
  have decl := h.initializer rhs (cell.write rhs.result strict)
  have code := (single_decl decl).statement
  have nil : (F.nil_0 : Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [item_cons decl.syntaxOK (tail := F.nil_0) (by rw [nil]; exact .nil),
    initialized_eq (name := h.place.key) (p := rhs.expr) h.place.name rhs.source,nil] at code
  exact code

theorem Resolution.redeclares (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x next v)
    (cell : Cell next.val l d k free old)
    {xs : List T} (first : (cx.val.atN 0).args = l :: xs) :
    let final := cell.after rhs.result
    Effect cfg st.val cx.val (.node "stat_var_decl" [repeatedList k x])
      final.val (result "normal" emptyRV) ∧
    Evaluation cfg final cx (identifier k) final v := by
  have decl := h.initializer rhs (cell.write rhs.result strict)
  have again := uninitialized (cfg := cfg) (name := h.place.key)
    decl.final (decl.context.later decl.frame) h.place.name
  have rest := single_decl again
  have code := (Declarations.cons decl rest).statement
  have nil : (F.nil_0 : Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [item_cons decl.syntaxOK rest.syntaxOK,
    initialized_eq (name := h.place.key) (p := rhs.expr) h.place.name rhs.source,
    item_cons again.syntaxOK (tail := F.nil_0) (by rw [nil]; exact .nil),
    bare_eq (name := h.place.key) h.place.name,nil] at code
  have installed : Cell (cell.after rhs.result).val l (table d k free v) k free v :=
    cell.install cell.name free rhs.result
  have resolved := installed.shadows (cfg := cfg) (decl.context.later decl.frame) h.mode first
  exact ⟨code,resolved.read installed⟩

end JsProof.JSCert.Typed.Invariant.Local
