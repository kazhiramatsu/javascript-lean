import Test262SmSuperHomeRealm

/-!
The inherited assertion succeeds exactly for the current this argument. The lexical home survives copying, detachment, explicit receiver replacement and arrow capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

def compare (expected : V) (h : Store) (f recv : V) : Option (Outcome Unit V) :=
  match f with
  | .object 13 => if HarnessSelf.equal recv expected then some (.normal .undef,h)
    else some (.typeError,h)
  | _ => none

def Applies (h : Store) (recv expected : V) :=
  SuperRef.call hooks 14 (constant recv) (constant (str "test")) (compare expected) h =
    some (.normal .undef,h)

theorem checks {h recv} (ok : Dispatch h 14 11 "test" 13 recv) (expected : V) :
    Applies h recv expected ↔ recv = expected := by
  unfold Applies
  rw [Dispatch.call ok]
  change (if HarnessSelf.equal recv expected then some (.normal .undef,h)
    else some (.typeError,h) : Option (Outcome Unit V)) = _ ↔ _
  cases e : HarnessSelf.equal recv expected
  · exact ⟨(fun bad => by cases bad),fun yes => by
      have f := (HarnessSelf.same_iff _ _).mpr yes
      rw [e] at f
      cases f⟩
  · exact ⟨fun _ => (HarnessSelf.same_iff _ _).mp e,fun _ => rfl⟩

def Uses (h : Store) (recv : V) :=
  Dispatch h 14 11 "test" 13 recv ∧ Applies h recv recv ∧
    ∀ expected, Applies h recv expected ↔ recv = expected

theorem uses {h : Store} (home : h.node 14 = some h3) (base : h.node 11 = some root)
    (recv : V) : Uses h recv := by
  have d : Dispatch h 14 11 "test" 13 recv := dispatch home rfl base rfl recv
  exact ⟨d,(checks d recv).mpr rfl,checks d⟩

def text (s : Text) : V := .primitive (.text s)

structure Bindings (s : Text) : Prop where
  setup : Built
  original : Uses active (.object 19)
  computed : Uses active (.object 19)
  relocated : Uses copied (.object 20)
  detached : AsyncActivation.bindThis 0 true .absent = .undef ∧ Uses copied .undef
  forwardedObject : Uses again (.object 21)
  forwardedPrimitive : Uses again (text s)
  lexical : SuperMethod.seek [.arrow,.method owner] = some owner ∧ Uses captured (.object owner.self)
  distinguishes : ¬ Applies copied (.object 20) (.object 19)

theorem bindings (s : Text) : Bindings s := by
  have u : Uses copied (.object 20) := uses rfl rfl _
  exact ⟨built,uses rfl rfl _,uses rfl rfl _,u,⟨rfl,uses rfl rfl _⟩,uses rfl rfl _,
    uses rfl rfl _,⟨rfl,uses rfl rfl _⟩,fun bad => by cases (u.2.2 _).mp bad⟩

end JsProof.Test262.SmSuperHome
