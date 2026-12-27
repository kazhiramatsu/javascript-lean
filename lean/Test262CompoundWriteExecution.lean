import Test262CompoundWriteRun

/-!
Bridge each accepted case to the shared assignment derivation,
including the real target, receiver, converted key and strictness.
Irrelevant mistakes in the RHS cannot explain a successful TypeError
check since the read and numeric operation must both be normal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def raw (p : Program) : Objects.Compound.Property.Raw := (obj,.primitive (.text p.name))

def location (p : Program) : Objects.Compound.Property.Location := (obj,p.key)

variable {p : Program} {b : Branch} {h t u w : World} {v old result : V}

theorem read_receiver (get : Get call h target p.key obj h.nodes.length (.normal v,t)) :
    p.actions.read h (raw p) = some (.normal (location p,v),t) :=
  (Objects.Compound.Property.read_iff (hooks := hooks) (h := h) (raw := raw p)).mpr
    (.normal (x := target) (t := h) rfl (.normal (x := p.key) (t := h) rfl
      (.normal (get_iff.mp get) rfl)))

theorem strict_failure (set : Set call u target p.key result obj u.nodes.length (.normal false,w)) :
    p.actions.write u (location p) result = some (.typeError,w) :=
  (Objects.Compound.Property.write_iff (hooks := hooks) (strict := true) (h := u)
    (ref := location p) (v := result)).mpr
      (.normal (x := target) (t := u) rfl ⟨_,set,rfl⟩)

theorem binary_or_logical {op : Operator}
    (normal : compute t old p.rhs op = some (.normal result,u))
    (no : p.actions.write u (location p) result = some (.typeError,w)) :
    Objects.Compound.Updated p.actions op t (location p) old p.rhs (.typeError,w) := by
  cases op with
  | binary => exact .normal normal (.failed no)
  | _ => cases normal; exact .failed no

theorem Reached.executed (ok : Reached p h b t) :
    Objects.Compound.Executes p.actions p.op h (b.out t) := by
  cases ok with
  | skipped get short =>
    exact .normal (x := raw p) (t := h) rfl (.normal (read_receiver get) (.short short))
  | rejected get no op set =>
    exact .normal (x := raw p) (t := h) rfl (.normal (read_receiver get)
      (.eval no (.normal (x := p.rhs) rfl (binary_or_logical op (strict_failure set)))))

theorem Reached.run (ok : Reached p h b t) :
    Objects.Compound.run p.actions p.op h = some (b.out t) :=
  Objects.Compound.run_iff.mpr ok.executed

theorem after_failure (ok : Reached p h .rejected w) :
    ∃ old t value u,
      Get call h target p.key obj h.nodes.length (.normal old,t) ∧ p.op.skip old = false ∧
      compute t old p.rhs p.op = some (.normal value,u) ∧
      Set call u target p.key value obj u.nodes.length (.normal false,w) ∧
      Objects.Compound.run p.actions p.op h = some (.typeError,w) := by
  have result := ok.run
  cases ok with
  | rejected get no op set => exact ⟨_,_,_,_,get,no,op,set,result⟩

theorem short (ok : Reached p h (.skipped v) t) :
    Get call h target p.key obj h.nodes.length (.normal v,t) ∧ p.op.skip v = true ∧
      Objects.Compound.run p.actions p.op h = some (.normal v,t) := by
  have result := ok.run
  cases ok with
  | skipped get yes => exact ⟨get,yes,result⟩
end JsProof.Test262.CompoundWrite
