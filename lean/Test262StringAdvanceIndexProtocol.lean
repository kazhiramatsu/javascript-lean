import Test262StringAdvanceIndexHook

/-! The pattern argument is an object. The 2025 and revised eligibility rules agree. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

theorem handled (get : Fetched x m s h u) (answer : Evaluated x m u (text s) out) :
    ∀ edition, Protocol.Executed edition (libraryOp x m s) (m.args s x.id) h
      (out.map some) := by
  have sent := delivered answer
  intro edition
  cases m <;> cases edition <;> exact .normal get sent

def invoke (x : Frame) (m : Method) (s : Text) (h : World) : Option (Objects.Value × World) := do
  let u ← fetch x m s h
  let (.normal v,t) ← evaluate x m u (text s) | none
  return (v,t)

structure Invoked (x : Frame) (m : Method) (s : Text) (h : World) (v : Objects.Value)
    (t : World) : Prop where
  protocol : ∀ edition, Protocol.Executed edition (libraryOp x m s) (m.args s x.id) h
    (.normal (some v),t)
  builtin : ∃ u, Fetched x m s h u ∧ Evaluated x m u (text s) (.normal v,t)

theorem invoked (ok : invoke x m s h = some (v,t)) : Invoked x m s h v t := by
  obtain ⟨u,get,run⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,acted,done⟩ := Assign.bind_some_iff.mp run
  split at done
  next val w eq =>
    cases eq
    cases done
    have call := evaluate_iff.mp acted
    exact ⟨handled (fetched get) call,u,fetched get,call⟩
  next => cases done

end JsProof.Test262.StringAdvanceIndex
