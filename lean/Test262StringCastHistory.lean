import Test262StringCastFunction

/-! Primitive GetV may allocate a wrapper, and even a failed getter
can leave a fresh error object behind. Neither loses the accumulated
counter history or changes the program's binding set. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open StringScripts (World State)

def primitive (h : World) (v : Objects.Value) (k : Key) : Option (Outcome State Objects.Value) :=
  match v with
  | .primitive d =>
    if StringEdition.supported d then StringCallback.primitiveGet h v k else none
  | _ => none

def ops (fs : Registry) : Strings.Protocol.Ops State :=
  let base := {StringScripts.operations with
    conversion.call := call fs,conversion.callable := callable fs}
  ⟨base,StringEdition.symbol,primitive⟩

theorem getter (step : Get StringScripts.getter h i k v n out) : History h out.2 := by
  obtain ⟨_,_,read⟩ := step
  generalize Option.map _ _ = d at read
  cases read <;> exact ⟨rfl,[],rfl⟩

theorem boxed (ok : primitive h v k = some out) : History h out.2 := by
  cases v with
  | object | symbol => cases ok
  | primitive d =>
    rw [primitive] at ok
    split at ok
    next good =>
      obtain ⟨box,i,proof,_,read⟩ := StringCallback.primitive_read ok
      obtain ⟨o,j,t,_,wrapped,_,state⟩ := Boxing.wrapped StringEdition.boxing h
        (StringEdition.boxable good) (mode := .valueOf) trivial
      cases Option.some.inj ((Boxing.run_iff.mpr proof).symm.trans wrapped)
      refine composed ?_ (getter read)
      change History h t
      rw [History,state]
      exact ⟨rfl,[],rfl⟩
    next => cases ok

theorem branded (ok : StringScripts.isRegExp predicate h v = some out) : History h out.2 := by
  cases v with
  | primitive | symbol => cases ok;exact same _
  | object i =>
    obtain ⟨⟨result,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    have kept := getter (StringScripts.lookup_iff.mp hit)
    cases result <;> cases done <;> exact kept

theorem preserves (fs : Registry) : Strings.Protocol.Preserves (ops fs) History :=
  ⟨⟨⟨same,composed,fun hit => getter (StringScripts.lookup_iff.mp hit),
    fun {_ _ _ args _} hit => invoked (args := args) hit⟩,branded⟩,boxed⟩

theorem history (ok : Strings.Replacement.Dispatched .es2025 (ops fs) r h out) :
    History h out.heap := (preserves fs).dispatched ok

end JsProof.Test262.StringCast
