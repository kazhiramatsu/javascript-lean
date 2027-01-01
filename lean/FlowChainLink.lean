import FlowChainMatch

/-!
Translate only the place produced by a link. A freshly indexed
property has its base as receiver. An existing super reference can
have a different receiver and gets a separate hypothesis below.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.OptionalChain
open Test262
open Objects.Compound (chain)
variable {S I A : Type} {sys : Machine} {view : World → Objects.Heap S}
  {ops : Test262.ChainFlow.Ops S I A} {m : Module} {s t : World} {x : Val}
  {o : Operand} {p : Test262.ChainFlow.Place} {l : ChainLink}
  {a : Test262.ChainFlow.Action I A}

def result : ChainFlow.Place → Operand
  | .value v => .value v
  | .property b k _ => .ref (.member b k)
  | .cut => .value .undef

/-- Public names, computed keys and calls have representations in
both languages. A private lookup belongs to the module language. -/
inductive Hooks (sys : Machine) (view : World → Objects.Heap S) (m : Module)
    (ops : ChainFlow.Ops S I A) (s : World) (self x : Val) :
    ChainLink → ChainFlow.Action I A → Prop where
  | name {b k i} (key : ops.index (view s) i = some (.normal (keyValue k),view s)) :
      Hooks sys view m ops s self x (.get b k) (.index i)
  | index {b e i} (key : Matches sys view id s (eval m e) (ops.index (view s) i)) :
      Hooks sys view m ops s self x (.index b e) (.index i)
  | call {b args code}
      (params : Matches sys view id s (arguments m args) (ops.arguments (view s) code))
      (invoke : ∀ vs u, Runs sys (arguments m args) s (.ok vs) u →
        Matches sys view id u (Act.invoke x self vs) (ops.invoke (view u) x self vs)) :
      Hooks sys view m ops s self x (.call b args) (.apply code)

theorem Hooks.match_action (same : Hooks sys view m ops s p.thisValue x l a) :
    Matches sys view result s (chainAction m p.thisValue l x)
      (ChainFlow.perform ops p x (view s) a) := by
  cases same with
  | @name b k i key =>
    rw [chainAction,ChainFlow.perform,key]
    exact Matches.pure (f := result) (ChainFlow.Place.property x (keyValue k) x)
  | index key =>
    rw [chainAction,ChainFlow.perform]
    refine key.bind ?_
    intro k u _ _
    exact Matches.pure (f := result) (ChainFlow.Place.property x k x)
  | call params invoke =>
    rw [chainAction,rvalue,ChainFlow.perform]
    refine Matches.weaken ?_ (fun _ _ => sequence_iff)
    refine params.bind ?_
    intro vs u _ given
    refine (invoke vs u given).bind ?_
    intro y w _ _
    exact Matches.pure (f := result) (ChainFlow.Place.value y)

theorem nullish_eq (v : Val) : nullish v = ValueChoice.nullish v := by
  cases v with
  | primitive d => cases d <;> rfl
  | _ => rfl

end JsProof.Flow.OptionalChain
