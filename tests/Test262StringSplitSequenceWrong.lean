import Test262StringSplitSequence
import Test262Reflexivity
import Lean.Elab.Term

/-! The source, token stream, parsed program and initial output heap
are all checked by the kernel. Reification proposes intermediate values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitSequence.Wrong

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some p => some (check p)
    | none => none
  | .error _ => none

private theorem phased (source : String) (output : Bool) (t : Lex.Tokens × Program × Option Prefix)
    (tokens : lexAll source = .ok t.1) (parsed : parse t.1 = some t.2.1)
    (first : beginScript t.2.1.first = t.2.2.map resumeAt)
    (result : (t.2.2.map resumeAt).any (fun h => (run h t.2.1.rest).isSome) = output) :
    checked source = some output := by
  rw [checked,tokens]
  dsimp only
  rw [parsed]
  dsimp only
  rw [check,first,result]

elab "splitSeriesWrong%" raw:str : term => do
  let .ok ts := lexAll raw.getString | throwError "unsupported lexical structure"
  let some p := parse ts | throwError "unsupported split program"
  let answer := (beginScript p.first).map fun h =>
    Prefix.mk ((h.node RegExpIterator.globalId).getD {})
      (h.nodes.drop RegExpTextSeparator.initial.nodes.length)
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p,answer))

private def order_swappedInput : Lex.Tokens × Program × Option Prefix := splitSeriesWrong% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"xy\");assert.compareArray(c,[\"z\"]);"

theorem order_swapped : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"xy");assert.compareArray(c,["z"]);"# = some false :=
  phased _ _ order_swappedInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def unchecked_limitInput : Lex.Tokens × Program × Option Prefix := splitSeriesWrong% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\",\"w\"]);"

theorem unchecked_limit : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z","w"]);"# = some false :=
  phased _ _ unchecked_limitInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def extra_captureInput : Lex.Tokens × Program × Option Prefix := splitSeriesWrong% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\"]);assert.compareArray(\"/b\".split(/(\\/)/,2),[\"\",\"/\",\"b\"]);"

theorem extra_capture : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("/b".split(/(\/)/,2),["","/","b"]);"# = some false :=
  phased _ _ extra_captureInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def empty_captureInput : Lex.Tokens × Program × Option Prefix := splitSeriesWrong% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\"]);assert.compareArray(\"k\".split(/(x)?k/),[\"\",\"\",\"\"]);"

theorem empty_capture : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("k".split(/(x)?k/),["","",""]);"# = some false :=
  phased _ _ empty_captureInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#print axioms JsProof.Test262.StringSplitSequence.Wrong.order_swapped
#print axioms JsProof.Test262.StringSplitSequence.Wrong.unchecked_limit
#print axioms JsProof.Test262.StringSplitSequence.Wrong.extra_capture
#print axioms JsProof.Test262.StringSplitSequence.Wrong.empty_capture

end JsProof.Test262.StringSplitSequence.Wrong
