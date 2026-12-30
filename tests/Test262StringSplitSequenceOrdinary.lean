import Test262StringSplitSequence
import Test262Reflexivity
import Lean.Elab.Term

/-! The source, token stream, parsed program and initial output heap
are all checked by the kernel. Reification proposes intermediate values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitSequence.Ordinary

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

elab "splitSeriesOrdinary%" raw:str : term => do
  let .ok ts := lexAll raw.getString | throwError "unsupported lexical structure"
  let some p := parse ts | throwError "unsupported split program"
  let answer := (beginScript p.first).map fun h =>
    Prefix.mk ((h.node RegExpIterator.globalId).getD {})
      (h.nodes.drop RegExpTextSeparator.initial.nodes.length)
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p,answer))

private def orderedInput : Lex.Tokens × Program × Option Prefix := splitSeriesOrdinary% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\"]);"

theorem ordered : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);"# = some true :=
  phased _ _ orderedInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def slashInput : Lex.Tokens × Program × Option Prefix := splitSeriesOrdinary% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\"]);assert.compareArray(\"/b\".split(/(\\/)/,2),[\"\",\"/\"]);"

theorem slash : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("/b".split(/(\/)/,2),["","/"]);"# = some true :=
  phased _ _ slashInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def absentInput : Lex.Tokens × Program × Option Prefix := splitSeriesOrdinary% "var l=\"\";var a={toString:function(){l+=\"x\";return \":\";}};var b={valueOf:function(){l+=\"y\";return 1;}};var c=\"z:w\".split(a,b);assert.sameValue(l,\"yx\");assert.compareArray(c,[\"z\"]);assert.compareArray(\"k\".split(/(x)?k/),[\"\",undefined,\"\"]);"

theorem absent : checked r#"var l="";var a={toString:function(){l+="x";return ":";}};var b={valueOf:function(){l+="y";return 1;}};var c="z:w".split(a,b);assert.sameValue(l,"yx");assert.compareArray(c,["z"]);assert.compareArray("k".split(/(x)?k/),["",undefined,""]);"# = some true :=
  phased _ _ absentInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#print axioms JsProof.Test262.StringSplitSequence.Ordinary.ordered
#print axioms JsProof.Test262.StringSplitSequence.Ordinary.slash
#print axioms JsProof.Test262.StringSplitSequence.Ordinary.absent

end JsProof.Test262.StringSplitSequence.Ordinary
