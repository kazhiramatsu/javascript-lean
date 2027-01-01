import FlowCoercionInvariant

/-!
A computed update holds the receiver and converted key across the
read, right-hand side and write. A simple assignment delays conversion
until after the right-hand side. These rules use any request machine.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
open SourceConversion (Ready key_iff)
variable {sys : Machine} {m : Module} {h : Heap} {s t u z w a b : World}
  {i j : Nat} {k : Key} {ref : Reference} {v x y r : Val} {e f : Expr}
  {raw : Reference} {op : Binary} {out : Reply}

theorem pin_member (m : Module) (base : Val) (k : Key) :
    pin m (.member base (keyValue k)) = Act.pure (.member base (keyValue k)) := by
  cases k <;> rfl

theorem pin_super (m : Module) (base recv : Val) (k : Key) :
    pin m (.inherited base (keyValue k) recv) =
      Act.pure (.inherited base (keyValue k) recv) := by
  cases k <;> rfl

theorem Runs.retainKey (made : Runs sys (Act.toKey m (.object j)) s (.ok k) t)
    (i : Nat) :
    Runs sys (pin m (.member (.object i) (.object j))) s (.ok (.member (.object i) (keyValue k))) t :=
  made.thenDo .done

theorem Runs.retainSuper (made : Runs sys (Act.toKey m (.object j)) s (.ok k) t)
    (i : Nat) (recv : Val) :
    Runs sys (pin m (.inherited (.object i) (.object j) recv)) s
      (.ok (.inherited (.object i) (keyValue k) recv)) t :=
  made.thenDo .done

theorem retained_iff {ops : Objects.Conversion.Operations Slots} {sym : Nat}
    (ready : Ready sys m ops sym s (some .string) (.object j)) :
    Runs sys (pin m (.member (.object i) (.object j))) s (.ok ref) t ↔
      ∃ k h, Objects.Conversion.StringKey.Converts primitiveText ops sym s.heap (.object j)
        (.normal k,h) ∧ ref = .member (.object i) (keyValue k) ∧ t = {s with heap := h} := by
  constructor
  · intro ran
    have first : Runs sys (Act.bind (Act.toKey m (.object j)) fun name =>
        Act.pure (Reference.member (.object i) (keyValue name))) s (.ok ref) t := ran
    obtain ⟨name,_,made,ok⟩ := Proxy.bind_ok first
    cases ok
    obtain ⟨c,h,converted,eq,same⟩ := (key_iff ready).mp made
    cases c with
    | normal => cases eq; exact ⟨name,h,converted,rfl,same⟩
    | _ => cases eq
  · rintro ⟨name,h,converted,rfl,rfl⟩
    have made : Runs sys (Act.toKey m (.object j)) s (.ok name) {s with heap := h} :=
      (key_iff ready).mpr ⟨_,_,converted,rfl,rfl⟩
    exact made.retainKey i

theorem Runs.modifyEffects
    (lhs : Runs sys (evaluate m e) s (.ok (.ref raw)) u)
    (fixed : Runs sys (pin m raw) u (.ok ref) z)
    (read : Runs sys (Act.read m ref) z (.ok x) w)
    (strict : shortCircuit op x = none)
    (rhs : Runs sys (eval m f) w (.ok y) a)
    (convert : Runs sys (SourceConversion.binaryOp m op x y) a (.ok v) b)
    (write : Runs sys (Act.write m ref v) b out t) :
    Runs sys (eval m (.modify op e f)) s out t := by
  refine Runs.evalOperand (k := fun r => compound m r op (eval m f))
    (by rw [evaluate]; rfl) lhs ?_
  rw [compound]
  apply fixed.thenDo
  apply read.thenDo
  rw [replaceValue,strict]
  exact rhs.thenDo (convert.thenDo write)

theorem Runs.assignComputed
    (lhs : Runs sys (evaluate m e) s (.ok (.ref (.member (.object i) (.object j)))) u)
    (rhs : Runs sys (eval m f) u (.ok v) z)
    (converted : Runs sys (Act.toKey m (.object j)) z (.ok k) w)
    (write : Runs sys (Act.writeAt m i k v) w out t) :
    Runs sys (eval m (.assign e f)) s out t := by
  refine Runs.evalOperand (k := fun target => assignment m target (eval m f))
    (by rw [evaluate]; rfl) lhs ?_
  exact rhs.thenDo (converted.thenDo write)

end JsProof.Flow
