import Test262RegExpDuckSearchRun

/-! Synthetic /k/y at +0. With a non-writable outer lastIndex the
direct RegExp rejects the match-end write. The delegate advances to 1
before finally fails to copy the cursor back. Both signal TypeError. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)

def sticky : Row := ⟨⟨⟨[107],some [121]⟩,false⟩,⟨false,0⟩,[107]⟩

def inner (x : Instance) (n : Nat) : Lookup :=
  ⟨x.pair.j,lastKey,.primitive (.number (.ofNat n))⟩

def inspect (duck : Bool) (n : Nat) : Option World := do
  let x ← construct false duck sticky.request
  let (v,h) ← prepare sticky x .guarded
  let (true,u) ← branch x h .guarded | none
  let t ← invoke x u sticky.input true
  if (observe x v).check t && (inner x n).check t then some t else none

def Partial (duck : Bool) (n : Nat) :=
  ∃ x h u t, Constructed false sticky.request duck x ∧ Ready sticky x .guarded sticky.value h ∧
    Branch x h .guarded true u ∧ Invoked x u sticky.input true t ∧
    (observe x sticky.value).Read t ∧ (inner x n).Read t

theorem inspected (ok : (inspect duck n).isSome = true) : Partial duck n := by
  cases hit : inspect duck n with
  | none => rw [hit] at ok; cases ok
  | some t =>
    obtain ⟨x,build,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨v,h⟩,setup,rest⟩ := Assign.bind_some_iff.mp rest
    have initial := ready setup
    cases initial with
    | guarded made =>
      obtain ⟨⟨b,u⟩,guarded,done⟩ := Assign.bind_some_iff.mp rest
      cases b with
      | false => cases done
      | true =>
        obtain ⟨t,ran,done⟩ := Assign.bind_some_iff.mp done
        split at done
        next yes =>
          obtain ⟨outer,inside⟩ := Bool.and_eq_true_iff.mp yes
          exact ⟨x,h,u,t,constructed build,.guarded made,taken guarded,invoked ran,
            Lookup.read outer,Lookup.read inside⟩
        next => cases done

theorem direct_refusal : Partial false 0 := inspected (by decide +kernel)
theorem delegated_refusal : Partial true 1 := inspected (by decide +kernel)
theorem retained : Partial false 0 ∧ Partial true 1 := ⟨direct_refusal,delegated_refusal⟩

end JsProof.Test262.RegExpDuckSearch
