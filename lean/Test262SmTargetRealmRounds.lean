import Test262SmTargetRealmStore

/-!
Origin-stamped constructor identity and the exact comparison for every receiver. Equal-looking local and foreign object identifiers do not alias.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetRealm
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype)

open EvalOtherRealm (Realm)

-- The very same caller binding supplies the newTarget and (unless
-- the explicit argument is undefined) the actual parameter.
def argument (provided : Bool) (id : Nat) : V :=
  if provided then .object id else .undef

def call (origin : Ref) (provided : Bool) (i : Nat) : Option Frame := do
  let n ← unbox origin
  pure (CallTarget.enter n n [argument provided n] (some i))

def compare (frame : Frame) : Option Bool := do
  let [arg] := frame.args | none
  let target ← getNewTarget [some frame]
  pure (decide (target = arg))

theorem observed (n i : Nat) (provided : Bool) :
    let f := CallTarget.enter n n [argument provided n] (some i)
    call ⟨.other,n⟩ provided i = some f ∧ f.receiver = some (.object i) ∧
    (∀ outer, getNewTarget (some f::outer) = some (.object n)) ∧ compare f = some provided := by
  refine ⟨rfl,rfl,fun _ => rfl,?_⟩
  cases provided with
  | false => rfl
  | true =>
    change some (decide (Value.object n = .object n)) = some true
    rw [decide_eq_true rfl]

theorem local_rejected (n i : Nat) (provided : Bool) : call ⟨.home,n⟩ provided i = none := rfl

theorem unrelated (n m i : Nat) (diff : n ≠ m) :
    compare (CallTarget.enter n n [.object m] (some i)) = some false := by
  have ne : Value.object n ≠ .object m := by intro h;cases h;exact diff rfl
  change some (decide (Value.object n = .object m)) = some false
  rw [decide_eq_false ne]

structure Visit (p : Program) (_ : Nat) (h t : Store) : Prop where
  before : Active h
  entry : ∃ f, call imported p.supplied h.nodes.length = some f ∧
      f.receiver = some (.object h.nodes.length) ∧ compare f = some p.expected
  constructed : FunctionNew.Base.Constructed deny (assign (key p.keyName) (flag p.expected)) 0 7 1 h
    (.normal (.object h.nodes.length),t)
  tested : Get deny t h.nodes.length (key p.keyName) (.object h.nodes.length) 1
    (.normal (flag p.expected),t)
  next : t = write h (key p.keyName) (flag p.expected)

theorem Visit.agrees {p i h t} (ok : Visit p i h t) : p.supplied = p.expected := by
  obtain ⟨f,entered,_,checked⟩ := ok.entry
  obtain ⟨done,_,_,actual⟩ := observed 7 h.nodes.length p.supplied
  have eq := Option.some.inj (entered.symm.trans done)
  rw [eq] at checked
  exact Option.some.inj (actual.symm.trans checked)

theorem repeated {p : Program} (limit : p.count ≤ 2^53) (safe : Safe (key p.keyName))
    (same : p.supplied = p.expected) :
    ∃ t, Rounds p.count (Visit p) 0 p.count created t ∧ Active t := by
  refine SmTargetCall.execute (valid:=Active) limit ?_ _ (Nat.zero_add _) active
  intro i h _ start
  obtain ⟨done,recv,_,checked⟩ := observed 7 h.nodes.length p.supplied
  exact ⟨_,⟨start,⟨_,done,recv,checked.trans (congrArg some same)⟩,
    construct start safe,read ..,rfl⟩,start.kept _ _⟩

theorem visits_count {p : Program} {t} (ok : Rounds p.count (Visit p) 0 p.count created t) :
    t.nodes.length = created.nodes.length + p.count := by
  have inc : ∀ i h u, Visit p i h u → u.nodes.length = h.nodes.length + 1 := by
    intro i h u done
    rw [done.next,count]
  have len := ok.linear (fun h => h.nodes.length) 1 inc
  rw [Nat.mul_one] at len
  exact len

end JsProof.Test262.SmTargetRealm
