import Test262SmClassBoundDynamic

/-!
Both calls resolve this.bar on the captured receiver and bind the sole prefix argument to x. The model permits the same caller-supplied receiver to vary arbitrarily, including undefined on a bare call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

-- The only admitted dynamic body contains one ordinary Get and a
-- Number addition. Getter-backed or nonnumeric inputs lie outside it.
def body : BoundForward.Call Unit := fun h f self xs => do
  guard (f = 10)
  let .object i := self | none
  let [.primitive (.number v)] := xs | none
  let .primitive (.number k) ← Indexed.read h i (key "bar") | none
  let answer ← SmSuperUpdate.sum k v
  pure (.normal (.primitive (.number answer)),h)

theorem executes {h x b i parent} (ok : Wrapper h x b i parent) (this : V) :
    (captured x i).invoke body b this [] =
      (SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture)).map
        (fun y => (.normal (.primitive (.number y)),b)) := by
  change (Indexed.read b i (key "bar")).bind _ = _
  rw [ok.raw]
  change (SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture)).bind _ = _
  cases SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture) <;> rfl

def result (x : Experiment) : Bool :=
  match SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture) with
  | none => false
  | some y => HarnessSelf.equal (.primitive (.number y)) (num x.expected)

structure Returned (x : Experiment) (i : Nat) (b : Store) : Prop where
  base : Get deny b i (key "bar") (.object i) b.nodes.length (.normal (num x.receiver),b)
  value : ∀ self, (captured x i).invoke body b self [] = some (.normal (num x.expected),b)

theorem result_iff {h x b i parent} (ok : Wrapper h x b i parent) :
    result x = true ↔ Returned x i b := by
  unfold result
  constructor
  · intro good
    refine ⟨Indexed.get_data ok.raw deny,?_⟩
    intro self
    rw [executes ok]
    cases done : SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture) with
    | none => rw [done] at good;cases good
    | some y =>
      rw [done] at good
      have e := (HarnessSelf.same_iff (.primitive (.number y)) (num x.expected)).mp good
      rw [Option.map_some,e]
  · intro good
    have value := good.value .undef
    rw [executes ok] at value
    cases done : SmSuperUpdate.sum (.ofNat x.receiver) (.ofNat x.capture) with
    | none => rw [done] at value;cases value
    | some y =>
      rw [done] at value
      have eq : Objects.Value.primitive (.number y) = num x.expected :=
        Completion.normal.inj (congrArg Prod.fst (Option.some.inj value))
      exact (HarnessSelf.same_iff _ _).mpr eq

structure Calls (p : Program) : Prop where
  make : FunctionSubclass p
  wrappers : Wrapped p
  positive : p.instanceOf = true
  inherited : Returned p.first 11 (first p)
  nullBase : Returned p.detached 13 (last p)

def calls (p : Program) := legal p && p.instanceOf && result p.first && result p.detached

theorem calls_iff {p} : calls p = true ↔ Calls p := by
  rw [calls,Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff,legal_iff,
    result_iff (first_wrapper p),result_iff (second_wrapper p)]
  exact ⟨fun ⟨⟨⟨spell,h⟩,x⟩,y⟩ => ⟨created spell,wraps p,h,x,y⟩,
    fun ok => ⟨⟨⟨ok.make.spelling,ok.positive⟩,ok.inherited⟩,ok.nullBase⟩⟩

end JsProof.Test262.SmClassBound
