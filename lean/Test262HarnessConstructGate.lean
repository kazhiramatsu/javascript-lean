import Test262GlobalConstructorProbe
import Test262HarnessSelfAtom
import ObjectClassConstructor

/-!
Distinguish the helper's early Test262Error from a caught Reflect.construct TypeError. The latter rejects any argument list before a prototype lookup, including for generator functions with an own prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

inductive NonFunction where
  | missing | primitive (value : Datum) | object | array
  deriving Repr, Lean.ToExpr

def NonFunction.value : NonFunction → V
  | .missing => .undef
  | .primitive x => .primitive x
  | .object | .array => .object HarnessSelf.initial.nodes.length

theorem not_callable (x : NonFunction) : HarnessSelf.callable x.value = false := by
  cases x <;> rfl

def diagnostic := ascii "isConstructor invoked with a non-function value"

def handler (strict : Bool) (label : Text) :=
  TryCatch.catchAs "thrown" (HarnessSelf.catches strict (.object 2) (label ++ [32]))

def Caught (strict : Bool) (label : Text) :=
  ∃ e h, HarnessSelf.failWith diagnostic HarnessSelf.initial = some (.thrown e,h) ∧
    TryCatch.property h e "constructor" = some (.object 2) ∧
    TryFlow.Execution .undef (HarnessSelf.failWith diagnostic) (some (handler strict label))
      none HarnessSelf.initial (.returned .undef,h)

theorem throws_early (strict : Bool) (label : Text) : Caught strict label := by
  let err := HarnessSelf.initial.allocate {prototype := some 3,properties :=
    [TryCatch.field "message" (.primitive (.text diagnostic))]}
  have raised : HarnessSelf.failWith diagnostic HarnessSelf.initial =
      some (.thrown (.object err.1),err.2) := rfl
  have seen : handler strict label (.object err.1) err.2 = some (.returned .undef,err.2) := by
    cases strict <;> rfl
  exact ⟨_,_,raised,rfl,TryFlow.caught raised seen⟩

inductive Candidate where
  | ordinary | generator | arrow | array | map
  deriving Repr, Lean.ToExpr

def capability : Candidate → Bool
  | .array => true
  | .ordinary => ClassDefinition.Callable.ordinary.constructor
  | .generator => (ClassDefinition.Callable.nonConstructor .generator).constructor
  | .arrow => (ClassDefinition.Callable.nonConstructor .arrow).constructor
  | .map => (ClassDefinition.Callable.nonConstructor .method).constructor

inductive Constructible : Candidate → Prop where
  | ordinary : Constructible .ordinary
  | array : Constructible .array

theorem capability_iff : capability f = true ↔ Constructible f := by
  constructor
  · intro ok;cases f <;> first | cases ok;done | constructor
  · intro allowed;cases allowed <;> rfl

def base : Heap Unit :=
  ⟨[{},{prototype := some 0},
    (Arrays.build (some 0) 0 []).put (key "map") (.data (.object 4) true false true),
    {prototype := some 1,properties := [(key "prototype",.data (.object 2) false false false)]},
    {prototype := some 1}],()⟩

theorem map_path :
    Get GlobalConstructor.noCalls base 3 (key "prototype") (.object 3) 2 (.normal (.object 2),base) ∧
    Get GlobalConstructor.noCalls base 2 (key "map") (.object 2) 2 (.normal (.object 4),base) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

open GlobalConstructor (probe target candidate initial after arrayId enabled ops)

inductive Tested (f : Candidate) : Bool → Prop where
  | built (eligible : Constructible f)
      (out : probe (capability f) = some (.normal (.object 6),after))
      (fresh : ConstructorRealm.Created GlobalConstructor.realmOps candidate (initial true)
        (.normal 6,after)) : Tested f true
  | rejected (denied : ¬ Constructible f)
      (out : ∀ (store : Heap Unit) args build,
        Reflection.Construct.run (enabled (capability f)) ops 0 build store
          (.object target) args (some (.object candidate)) = some (.typeError,store)) : Tested f false

theorem tested (f : Candidate) : Tested f (capability f) := by
  cases ok : capability f with
  | true =>
    refine .built (capability_iff.mp ok) ?_ GlobalConstructor.allocated
    rw [ok];exact GlobalConstructor.normal
  | false =>
    refine .rejected (fun yes => Bool.false_ne_true (ok.symm.trans (capability_iff.mpr yes))) ?_
    intro store args build
    rw [ok]
    exact Reflection.Construct.invalid_new rfl rfl build

theorem helper_iff : GlobalConstructor.helper (capability f) = some v ↔ Tested f v := by
  rw [GlobalConstructor.reflects]
  constructor
  · intro ok;cases ok;exact tested f
  · intro ok
    cases ok with
    | built yes => exact congrArg some (capability_iff.mpr yes)
    | rejected no => exact congrArg some (Bool.eq_false_iff.mpr fun yes => no (capability_iff.mp yes))

end JsProof.Test262.HarnessConstruct
