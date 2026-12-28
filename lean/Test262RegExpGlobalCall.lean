import Test262RegExpGlobalSetup

/-! One ordinary exec function returns a fresh single-element array on
its first call after a reset, then null. The read of the mutable count
goes through the same environment on each call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobal
open Objects
open Values (Text Number)
open StringScripts (State World)
open RegExpClosures (localVar write read_back increment incremented)
open RegExpExecArguments (argument own_element)
open StringMatchIterator (builtinExec)
open RegExpActions (Callback)

def reset (f : Function) (h : World) := write h f.counter (.primitive (.number .posZero))

theorem reset_count (f : Function) (h : World) :
    localVar (reset f h) f.counter = some (.primitive (.number .posZero)) := read_back ..

def callback : Callback Function := fun f h _ _ => do
  let u ← increment h f.counter
  let .primitive d ← localVar u f.counter | none
  let arg := if Harness.strict d (.number (.ofNat 1)) then some f.item else none
  let (v,t) ← argument u arg
  return (.normal v,t)

structure Called (f : Function) (h : World) (out : RegExpClosures.Reply) : Prop where
  result : ∃ k u, k < ArraySearch.limit ∧ increment h f.counter = some u ∧
    localVar h f.counter = some (.primitive (.number (.ofNat k))) ∧
    localVar u f.counter = some (.primitive (.number (.ofNat (k+1)))) ∧
    (if k = 0 then
      ∃ j o, out.1 = .normal (.object j) ∧ u.node j = none ∧ out.2.node j = some o ∧
        o.own RegExpExec.zeroKey = some (.fresh (.primitive (.text f.item)))
    else out = (.normal (.primitive .null),u))

theorem first_iff (small : n < ArraySearch.limit) :
    Harness.strict (.number (.ofNat (n+1))) (.number (.ofNat 1)) = true ↔ n = 0 := by
  change (Number.ofNat (n+1)).strictEqual (.ofNat 1) = true ↔ _
  have exacts := Number.strict_int_iff (a := .ofNat (n+1)) (b := .ofNat 1)
    (Nat.le_trans small (show ArraySearch.limit ≤ 2^53 by decide)) (by decide)
  rw [Number.ofInt_ofNat,Number.ofInt_ofNat] at exacts
  rw [exacts]
  exact ⟨fun eq => Nat.succ.inj (Int.ofNat.inj eq),fun eq => by subst n;rfl⟩

theorem called (ok : callback f h i s = some out) : Called f h out := by
  obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨k,small,before,after,_⟩ := incremented hit
  refine ⟨k,u,small,hit,before,after,?_⟩
  rw [after] at rest
  dsimp only [Bind.bind,Option.bind] at rest
  split
  next yes =>
    rw [ite_eq_left ((first_iff small).mpr yes)] at rest
    change (argument u (some f.item)).bind (fun p => some (Objects.Completion.normal p.1,p.2)) =
      some out at rest
    obtain ⟨⟨v,t⟩,made,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨j,o,rfl,fresh,existsNode,zero⟩ := own_element u f.item made
    exact ⟨j,o,rfl,fresh,existsNode,zero⟩
  next no =>
    rw [ite_eq_right (fun eq => no ((first_iff small).mp eq))] at rest
    cases rest
    rfl

def native (fn : ObjectId) (f : Function) (r : Receiver) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
    getter := StringFlags.getter r.scope
    strings.conversion.callable := RegExpActions.callable (some (fn,f))
    strings.conversion.call := RegExpActions.call (some (fn,f)) callback}

def ops (fn : ObjectId) (f : Function) (r : Receiver) : Objects.RegExpMatches.Ops State where
  exec := RegExpCore.dispatch (native fn f r)
    (fun i => if i = r.id then some r.source.code else none) builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

theorem custom (different : fn ≠ builtinExec)
    (ok : RegExpExec.call (ops fn f r).exec i s (.object fn) h = some out) :
    Called f h out := by
  have ne : Objects.Value.object fn ≠ .object builtinExec :=
    fun eq => different (Objects.Value.object.inj eq)
  change RegExpCore.invoke (native fn f r) _ builtinExec h (.object fn)
    (.object i) [.primitive (.text s)] = some out at ok
  rw [RegExpCore.invoke,ite_eq_right ne] at ok
  exact called (((RegExpActions.call_exact callback f h fn i s).2).symm.trans ok)

end JsProof.Test262.RegExpGlobal
