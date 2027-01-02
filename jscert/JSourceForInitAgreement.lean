import JSourceForInitOriginal

/-! Compare the loop with the Test262 object lookup, including arbitrary unevaluated tails. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

theorem ForInit.skip (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (more : Typed.Invariant.Source (.seq itemType) rest.val)
    (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hb : body.val.ok = true) :
    Execution.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (F.stat_for_var_5 labs (ForInit.items valid.1 dot rest) guard change body) out) ↔
      Receiver.Run .restricted valid cfg strict dot out := by
  rw [ForInit.early valid cfg strict dot more hl hg hc hb,Receiver.iff]
  exact ((Accessor.denied valid.1 cfg (Receiver.context 65538 strict)).2.1 out).symm

theorem ForInit.agreement (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (more : Typed.Invariant.Source (.seq itemType) rest.val)
    (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hb : body.val.ok = true) :
    let a := Accessor.Example.restricted
    Execution.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (F.stat_for_var_5 labs (ForInit.items valid.1 dot rest) guard change body) out) ↔
      ∃ result, Objects.get a.run (a.graph word) 2 (.string word) (.object 2) 2 =
        some result ∧ Accessor.project (Accessor.poisoned valid.1) result.1 = some out.val :=
  (ForInit.skip valid cfg strict dot more hl hg hc hb).trans
    (Receiver.agreement .restricted valid cfg strict dot out)

theorem ForInit.silent_excluded (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    let ready := Accessor.final valid.1 Accessor.restricted_live
    let silent := F.out_ter_2 (TypeErrorBox.after ready.state ready.alloc) F.resvalue_empty_0
    let a := Accessor.Example.restricted
    Typed.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (ForInit.program valid.1 dot) silent) ∧
    ¬ ∃ result, Objects.get a.run (a.graph word) 2 (.string word) (.object 2) 2 =
        some result ∧ Accessor.project (Accessor.poisoned valid.1) result.1 = some silent.val := by
  intro ready silent a
  have bad := ForInit.original_ambiguous valid cfg strict dot
  exact ⟨bad.2.1,fun h => bad.2.2.2.2 ((ForInit.agreement (out := silent) valid cfg strict dot
    ForInit.no_items ForInit.no_labels ForInit.test_ok ForLoop.no_init_clean ForInit.empty_ok).mpr h)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ForInit.skip
#print axioms JsProof.JSCert.Source.ForInit.agreement
#print axioms JsProof.JSCert.Source.ForInit.silent_excluded
