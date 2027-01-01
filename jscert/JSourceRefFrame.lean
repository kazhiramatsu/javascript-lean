import JSourceRefContext

/-! Connect each optional Setup.write to an actual reference and
    assignment continuation at the state returned by the setup. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

variable {p : StringExotic.Setup} {x : Datum} {program : StringExotic.Program} {helpers : Bool}
  {f : StringAdd.Frame cfg cx mode p post addr}

def StringRef.Writes (f : StringAdd.Frame cfg cx mode p post addr)
    (write : p.write = some (word,x)) : Prop :=
  let j := StringWrite.job f write
  j.ptr = addr ∧ j.world true = p.after ∧
    (∀ entry enabled out, StringRef.Run j cfg entry cx mode enabled out ↔
      enabled = true ∧ out.val = normalOut post.val (.val (.primitive x))) ∧
    (∀ entry out, StringRef.Old j cfg entry cx mode out ↔
      word ≠ Restore.decimalUnits ∧ out.val = normalOut post.val (.val (.primitive x))) ∧
    StringAdd.Writes f word x

theorem StringRef.writes (f : StringAdd.Frame cfg cx mode p post addr)
    (write : p.write = some (word,x)) : StringRef.Writes f write := by
  let j := StringWrite.job f write
  obtain ⟨ptr,after,world,put⟩ := StringWrite.begin_write f write
  have actual := StringAdd.assignment f write
  have reached : true = j.current.isNone ∧ F.out_void_1 post = j.reply mode true :=
    j.run_iff.mp put
  have result : ∀ o : E .t_out, o = StringRef.exit j mode true ↔
      o.val = normalOut post.val (.val (.primitive x)) := by
    intro o
    have answer := StringRef.normal_value (enabled:=true) (mode:=mode) j (.inl rfl)
    change (StringRef.exit j mode true).val = normalOut j.commit.val (.val (.primitive x)) at answer
    rw [show j.commit = post from after] at answer
    exact ⟨fun eq => (congrArg Subtype.val eq).trans answer,fun eq => Subtype.ext (eq.trans answer.symm)⟩
  refine ⟨ptr,world,?_,?_,actual⟩
  · intro entry enabled out
    rw [StringRef.run_iff,← reached.1]
    exact and_congr_right fun eq => eq.symm ▸ result out
  · intro entry out
    obtain ⟨name,_,historical,_⟩ := actual
    have old : ∀ prior, j.Original cfg cx mode prior ↔
        word ≠ Restore.decimalUnits ∧ prior = j.reply mode true := by
      intro prior
      rw [←reached.2]
      rw [StringWrite.Original,show j.ptr = addr from ptr]
      exact historical prior
    rw [StringRef.historical_steps]
    constructor
    · rintro ⟨prior,store,tail⟩
      obtain ⟨bound,rfl⟩ := (old prior).mp store
      exact ⟨bound,(result out).mp ((StringRef.finish j).mp tail)⟩
    · rintro ⟨bound,normal⟩
      exact ⟨_,(old _).mpr ⟨bound,rfl⟩,(StringRef.finish j).mpr ((result out).mpr normal)⟩

def StringRef.Compared (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (program : StringExotic.Program) : Prop :=
  StringAdd.Verified cfg cx mode helpers program ∧
  ∃ post addr, ∃ f : StringAdd.Frame cfg cx mode program.setup post addr,
    (∀ k x, ∀ write : program.setup.write = some (k,x), StringRef.Writes f write) ∧
    ∀ (i : Nat) a, program.tests[i]? = some a → StringGet.Certified cfg post cx addr program.setup a

theorem StringRef.compared_iff :
    StringRef.Compared cfg cx mode helpers program ↔
      StringAdd.Comparison cfg cx mode helpers program := by
  constructor
  · rintro ⟨verified,post,l,frame,writes,all⟩
    exact ⟨verified,post,l,frame,fun k x eq => (writes k x eq).2.2.2.2,all⟩
  · rintro ⟨verified,post,l,frame,_,all⟩
    exact ⟨verified,post,l,frame,fun _ _ => StringRef.writes frame,all⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.writes
#print axioms JsProof.JSCert.Source.StringRef.compared_iff
