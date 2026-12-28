import Test262AnnexOverwriteGlobal

/-!
An existing nonconfigurable writable property is eligible under CreateGlobalVarBinding. It is reused without reinitialization. Evaluation of the selected block updates only the value and leaves the old function intact in the heap, although f now denotes the new function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexOverwrite
open GeneratorMeta (key num str functionProto repack unpack)
open AnnexEval (State V Form bindings enter executeBlock)
open Values (Text)

def additional (s : State) (form : Form) :=
  if AnnexConflict.alternate form then
    {s with globals := s.globals.put (key "_f") (.data .undef true true true)}
  else s

theorem with_existing (form flags v) :
    bindings .absent .global true form.declarations (put realm flags v) =
      some (additional (put realm flags v) form) := by
  cases form <;> rfl

def prepared (form : Form) (old : Text) := additional (first old) form

theorem intact (form old) : bindings .absent .global true form.declarations (first old) =
      some (prepared form old) ∧
    (prepared form old).globals.own (key "f") = some (writable.data original) :=
  by cases form <;> exact ⟨rfl,rfl⟩

def installed (form : Form) (old result : Text) :=
  let e := enter (prepared form old) (.text result)
  put e.state writable e.localF

theorem published (form old result) :
    executeBlock .global ⟨form,.text result⟩ (prepared form old) =
      some (installed form old result) := by
  rw [AnnexEval.executeBlock_iff]
  refine ⟨AnnexEval.selects _,AnnexEval.publish_iff.mp ?_⟩
  cases form <;> rfl

theorem retained (form old result) :
    (installed form old result).globals.own (key "f") = some (writable.data replacement) ∧
    AnnexEval.get (installed form old result) .global .f = some replacement ∧
    AnnexEval.invoke (installed form old result) original = some (.primitive (.text old)) ∧
    AnnexEval.invoke (installed form old result) replacement = some (.primitive (.text result)) :=
  by cases form <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem names (form old result) :
    let h := (installed form old result).functions.heap
    ∃ a b, h.node (globalId + 2) = some a ∧ h.node (globalId + 4) = some b ∧
      a.own (key "name") = some (.data (str "value") false false true) ∧
      b.own (key "name") = some (.data (str "f") false false true) ∧
      a.prototype = some functionProto ∧ b.prototype = some functionProto := by
  cases form <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def run (form : Form) (old result : Text) : Option (State × V × V) := do
  let s ← define (anonymous old) writable original
  let u ← bindings .absent .global true form.declarations s
  let t ← executeBlock .global ⟨form,.text result⟩ u
  let v ← AnnexEval.get t .global .f
  let kind ← AnnexEval.evaluate t v .functionType
  let out ← AnnexEval.invoke t v
  pure (t,kind,out)

theorem values (form old result) :
    run form old result =
      some (installed form old result,str "function",.primitive (.text result)) := by
  obtain ⟨_,got,_,call⟩ := retained form old result
  exact repack (before old).1 (repack (intact form old).1 (repack (published ..)
    (repack got (repack (AnnexBinding.recognizable call) (repack call rfl)))))

end JsProof.Test262.AnnexOverwrite
