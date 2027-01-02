import FlowFunctionAliasPrivate

/-!
The scripts start at the common intrinsic heap, using the declaration
object for the corresponding global scope. The recursive nest is
parametric in the heap payload, extending the unit-heap interface with
a usable poststate while preserving all existing nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAliasComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter setup readAt putAt)
open FunctionNew (Form base)
open FunctionAlias (Mode)
open FunctionAlias.Copy (text)
open FunctionNewComposition (ordinary ordinary_eq)
open FunctionReturnComposition (declare declare_eq read read_eq put put_eq result result_eq
  inspect inspect_eq create create_eq lift lift_bind start answer answer_iff after peeking seeing)
open EvalBaseComposition (fresh fresh_eq Compiled Models)
variable {A B S : Type} {h t : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionAlias.Program}

abbrev Script := FunctionAlias.Program

def initial : Script → World
  | .copy fixed form .. => base {globals := FunctionAlias.Copy.declared fixed form}
  | .alias _ shared .. => base {globals := if shared then FunctionAlias.Copy.createGlobal {} "obj" .undef else {}}
  | _ => base {}

def build : Script → Code World Unit
  | .argument field _ => start "__func" field.names.length
  | .copy .. => start FunctionAlias.Copy.first 2
  | .alias .. => start "__FACTORY" 0
  | .expression k _ => start "__func" k.names.length
  | _ => .done ()

def root : Script → World
  | .argument field _ => setup "__func" field.names.length
  | .copy fixed form .. => caller fixed form
  | .alias _ shared .. => FunctionAlias.Slot.context shared
  | .expression k _ => FunctionAlias.PrivateName.realm k
  | _ => base {}

theorem build_eq (p : Script) : store (build p) (initial p) = some (root p) := by
  cases p <;> rfl

def runBody (strict : Bool) : Script → Code World (List V)
  | .name n _ => lift (typeOf n strict) fun v => [v]
  | .chain n => chain n
  | .argument field x => lift (objectCall strict field x.value) fun v => [v]
  | .copy _ form a b suffix .. => copy strict form a b suffix
  | .alias _ shared n s .. => followSlot strict shared (num n) (text s)
  | .expression k _ => expression strict k

def run (strict : Bool) (p : Script) := (build p).bind fun _ => runBody strict p

theorem run_eq (strict p) :
    answer (run strict p) (initial p) = FunctionAlias.execute strict p := by
  have e : effect (run strict p) (initial p) = effect (runBody strict p) (root p) := by
    rw [run,resume,build_eq];rfl
  rw [answer,e,← answer]
  cases p with
  | name n _ => dsimp only [runBody,root]; rw [lift_bind,type_eq]; rfl
  | chain n => exact chain_eq n
  | argument field s => dsimp only [runBody,root]; rw [lift_bind,object_eq];rfl
  | copy => exact copy_eq ..
  | alias => exact followSlot_eq ..
  | expression => exact expression_eq ..

theorem run_iff {xs} :
    (∃ t, Trace (run strict p) (initial p) xs t) ↔ FunctionAlias.execute strict p = some xs := by
  rw [← answer_iff,run_eq]

theorem missing (form a b suffix u v) (xs t) :
    let script := FunctionAlias.Program.copy false form a b suffix u v
    ¬Trace (run true script) (initial script) xs t := by
  intro script ran
  have eq := run_iff.mp ⟨t,ran⟩
  unfold script at eq
  rw [FunctionAlias.strict_unbound] at eq; cases eq

theorem continuation {k : List V → Code World A} {a : A} (mode : p.mode.includes strict = true) :
    Trace ((run strict p).bind k) (initial p) a t ↔
      ∃ u, Trace (run strict p) (initial p) p.actual u ∧ Trace (k p.actual) u a t := by
  constructor
  · intro ran
    obtain ⟨xs,u,first,last⟩ := bind_iff.mp ran
    have eq := run_iff.mp ⟨u,first⟩
    rw [FunctionAlias.run strict p mode,Option.some.injEq] at eq
    exact ⟨u,eq.symm ▸ first,eq.symm ▸ last⟩
  · rintro ⟨u,first,last⟩; exact bind_iff.mpr ⟨_,_,first,last⟩

end JsProof.Test262.FunctionAliasComposition
