import Test262ErrorFamilyAllocation
import Test262ErrorFamilyFacts
import Test262NumberText
import ObjectErrorText
import Test262ThrowValueLaws

/-!
Primitive message expressions are side-effect free. Conversion can therefore precede fresh allocation in this fragment. The second argument, when present, is a String primitive and does not provide a cause. Calls after allocation use Error.prototype.toString on the actual object, reading name before message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryErrors
open JsProof.Values (Number Text)
open ErrorFamily (Family World Message)
open GeneratorMeta (V unpack repack)

inductive Argument where
  | text (t : Text)
  | number (n : Nat)
  deriving Lean.ToExpr

def Argument.convert : Argument → Option Text
  | .text t => some t
  | .number n => NumberText.render (.ofNat n)

theorem number_text {n t} (hit : (Argument.number n).convert = some t) :
    NumberText.spelling (.ofNat n) = t ∧
      NumericText.toNumber t = some (NumberText.canonical (.ofNat n)) :=
  NumberText.render_iff.mp hit

structure Invocation where
  family : Family
  construct : Bool
  arg : Argument
  extra : Option (Text × Text)
  deriving Lean.ToExpr

def Invocation.create (p : Invocation) (s : World) : Option (V × World) := do
  let msg ← p.arg.convert
  s.invoke p.family.name p.construct (.given msg)

theorem extra_strings (p : Invocation) (s : World) (x y : Text) :
    Invocation.create {p with extra := some (x,y)} s = Invocation.create {p with extra := none} s :=
  rfl

theorem direct (p : Invocation) :
    let initial : World := {helpers := .plain}
    Invocation.create {p with construct := true} initial =
      Invocation.create {p with construct := false} initial := by
  intro h
  have eq : ∀ msg, h.invoke p.family.name true msg = h.invoke p.family.name false msg :=
    fun m => (ErrorFamily.call_matches_new .plain p.family m).symm
  unfold Invocation.create
  dsimp only
  cases p.arg.convert with
  | none => rfl
  | some msg => exact eq (.given msg)

theorem creates {p : Invocation} {s v t} (hit : p.create s = some (v,t)) :
    ∃ msg proto i, p.arg.convert = some msg ∧
      s.invoke p.family.name p.construct (.given msg) = some (v,t) ∧
      v = .object i ∧ s.heap.node i = none ∧ t.role i = .instanceData ∧
      t.heap.node i = some (ErrorFamily.errorObject proto (.given msg)) ∧
      (ErrorFamily.errorObject proto (.given msg)).own (GeneratorMeta.key "message") =
        some (.data (.primitive (.text msg)) true false true) := by
  obtain ⟨msg,converted,ran⟩ := unpack hit
  obtain ⟨_,_,proto,_,_,_,made⟩ := ErrorFamily.invokes ran
  obtain ⟨i,ref,fresh,node,role,_⟩ := ErrorFamily.built s proto (.given msg)
  change (s.build proto (.given msg)).1 = _ at ref
  change (s.build proto (.given msg)).2.heap.node i = _ at node
  change (s.build proto (.given msg)).2.role i = _ at role
  rw [made] at ref node role
  exact ⟨msg,proto,i,converted,ran,ref,fresh,role,node,ErrorFamily.message_field ..⟩

def calls : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
def ops : Objects.Strings.Ops Unit :=
  ⟨⟨NumberText.render,fun _ => none,fun _ => none⟩,
    ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,0,fun _ _ => none⟩

def toString (h : World) (v : V) : Option (Text × World) := do
  let (.normal (.primitive (.text t)),w) ← Objects.ErrorText.invoke ops calls h.heap v | none
  pure (t,{h with heap := w})

theorem converted {h v output t} (ok : toString h v = some (output,t)) :
    ∃ i name u msg,
      v = .object i ∧
      Objects.ErrorText.ReadField ops calls h.heap i Objects.ErrorText.nameKey
        Objects.ErrorText.defaultName (.normal name,u) ∧
      Objects.ErrorText.ReadField ops calls u i Objects.ErrorText.messageKey []
        (.normal msg,t.heap) ∧ output = Objects.ErrorText.join name msg ∧
      Text.Representable output := by
  obtain ⟨⟨status,k⟩,ran,eq⟩ := unpack ok
  cases status with
  | normal val =>
    obtain ⟨i,name,u,msg,used,first,second,rfl,good⟩ :=
      Objects.ErrorText.result (Objects.ErrorText.invoke_iff.mp ran)
    cases eq
    exact ⟨i,name,u,msg,used,first,second,rfl,good⟩
  | _ => cases eq

end JsProof.Test262.TryErrors
